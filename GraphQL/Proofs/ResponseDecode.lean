import GraphQL.Response

namespace GraphQL.Response

open Lean (Json)

def StringShape (j : Json) (s : String) : Prop :=
  j = .str s

def ArrayShape (j : Json) (xs : Array Json) : Prop :=
  j = .arr xs

def BoolShape (j : Json) (b : Bool) : Prop :=
  j = .bool b

def IntShape (j : Json) (i : Int) : Prop :=
  ∃ raw, j = .num raw ∧ j.getInt? = .ok i

def NatShape (j : Json) (n : Nat) : Prop :=
  ∃ raw, j = .num raw ∧ j.getNat? = .ok n

def FieldShape {α : Type} (accepts : Json → α → Prop) (name : String)
    (j : Json) (value : α) : Prop :=
  match j with
  | .obj _ => ∃ raw, member? j name = some raw ∧ accepts raw value
  | _ => False

def IndexShape {α : Type} (accepts : Json → α → Prop) (i : Nat)
    (j : Json) (value : α) : Prop :=
  match j with
  | .arr values => ∃ raw, values[i]? = some raw ∧ accepts raw value
  | _ => False

def NullableShape {α : Type} (accepts : Json → α → Prop)
    (j : Json) (value : Option α) : Prop :=
  match j with
  | .null => value = none
  | _ => ∃ decoded, accepts j decoded ∧ value = some decoded

def NonNullShape {α : Type} (accepts : Json → α → Prop)
    (j : Json) (value : α) : Prop :=
  j ≠ .null ∧ accepts j value

def ResponseDecodeSound {α : Type} (accepts : Json → α → Prop)
    (json : Json) (response : Response α) : Prop :=
  match json with
  | .obj _ =>
      (match json.getObjVal? "data" with
       | .error _ => response.data = .absent
       | .ok .null => response.data = .null
       | .ok raw =>
           ∃ decoded, accepts raw decoded ∧ response.data = .value decoded) ∧
      (match json.getObjVal? "errors" with
       | .error _ => response.errors = #[]
       | .ok value =>
           ∃ entries : Array Json,
             value.getArr? = .ok entries ∧
               entries.mapM decodeError = .ok response.errors) ∧
      response.extensions = member? json "extensions"
  | _ => False

structure ResponseDecodeContract : Prop where
  asString_ok :
    ∀ {j : Json} {s : String},
      asString j = .ok s → StringShape j s
  asArray_ok :
    ∀ {j : Json} {xs : Array Json},
      asArray j = .ok xs → ArrayShape j xs
  asBool_ok :
    ∀ {j : Json} {b : Bool},
      asBool j = .ok b → BoolShape j b
  asInt_ok :
    ∀ {j : Json} {i : Int},
      asInt j = .ok i → IntShape j i
  asNat_ok :
    ∀ {j : Json} {n : Nat},
      asNat j = .ok n → NatShape j n
  field_ok :
    ∀ {α : Type} (decode : Json → Except DecodeError α)
      (accepts : Json → α → Prop),
      (∀ raw value, decode raw = .ok value → accepts raw value) →
      ∀ (name : String) (j : Json) (value : α),
        field name decode j = .ok value →
        FieldShape accepts name j value
  index_ok :
    ∀ {α : Type} (decode : Json → Except DecodeError α)
      (accepts : Json → α → Prop),
      (∀ raw value, decode raw = .ok value → accepts raw value) →
      ∀ (i : Nat) (j : Json) (value : α),
        index i decode j = .ok value →
        IndexShape accepts i j value
  nullable_ok :
    ∀ {α : Type} (decode : Json → Except DecodeError α)
      (accepts : Json → α → Prop),
      (∀ raw value, decode raw = .ok value → accepts raw value) →
      ∀ (j : Json) (value : Option α),
        nullable decode j = .ok value →
        NullableShape accepts j value
  nonNull_ok :
    ∀ {α : Type} (decode : Json → Except DecodeError α)
      (accepts : Json → α → Prop),
      (∀ raw value, decode raw = .ok value → accepts raw value) →
      ∀ (j : Json) (value : α),
        nonNull decode j = .ok value →
        NonNullShape accepts j value
  response_ok :
    ∀ {α : Type} (decodeData : Json → Except DecodeError α)
      (accepts : Json → α → Prop),
      (∀ raw decoded, decodeData raw = .ok decoded → accepts raw decoded) →
      ∀ (json : Json) (response : Response α),
        decodeResponse decodeData json = .ok response →
        ResponseDecodeSound accepts json response

theorem responseDecode_contract : ResponseDecodeContract := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `asString` accepts only strings.
    intro j s h
    cases j <;> simp_all [asString, StringShape]
  · -- `asArray` accepts only arrays.
    intro j xs h
    cases j with
    | arr a =>
        simp [asArray, Json.getArr?,
          show (pure a : Except String (Array Json)) = .ok a from rfl] at h
        cases h
        rfl
    | null => simp [asArray, Json.getArr?] at h
    | bool b => simp [asArray, Json.getArr?] at h
    | num n => simp [asArray, Json.getArr?] at h
    | str s => simp [asArray, Json.getArr?] at h
    | obj o => simp [asArray, Json.getArr?] at h
  · -- `asBool` accepts only booleans.
    intro j b h
    cases j with
    | bool v =>
        simp [asBool, Json.getBool?,
          show (pure v : Except String Bool) = .ok v from rfl] at h
        cases h
        rfl
    | null => simp [asBool, Json.getBool?] at h
    | num n => simp [asBool, Json.getBool?] at h
    | str s => simp [asBool, Json.getBool?] at h
    | arr a => simp [asBool, Json.getBool?] at h
    | obj o => simp [asBool, Json.getBool?] at h
  · -- `asInt` accepts only JSON numbers that are integral.
    intro j i h
    cases j with
    | num raw =>
        cases hg : Json.getInt? (Json.num raw) with
        | ok v =>
            simp only [asInt, hg] at h
            cases h
            exact ⟨raw, rfl, hg⟩
        | error e => simp [asInt, hg] at h
    | null => simp [asInt, Json.getInt?] at h
    | bool b => simp [asInt, Json.getInt?] at h
    | str s => simp [asInt, Json.getInt?] at h
    | arr a => simp [asInt, Json.getInt?] at h
    | obj o => simp [asInt, Json.getInt?] at h
  · -- `asNat` accepts only JSON numbers that are nonnegative integers.
    intro j n h
    cases j with
    | num raw =>
        cases hg : Json.getNat? (Json.num raw) with
        | ok v =>
            simp only [asNat, hg] at h
            cases h
            exact ⟨raw, rfl, hg⟩
        | error e => simp [asNat, hg] at h
    | null => simp [asNat, Json.getNat?] at h
    | bool b => simp [asNat, Json.getNat?] at h
    | str s => simp [asNat, Json.getNat?] at h
    | arr a => simp [asNat, Json.getNat?] at h
    | obj o => simp [asNat, Json.getNat?] at h
  · -- A decoded member keeps the object and member it came from.
    intro α decode accepts hacc name j value h
    cases j with
    | obj kvs =>
        simp only [field] at h
        cases hm : member? (Json.obj kvs) name with
        | some raw =>
            cases hd : decode raw with
            | ok v =>
                simp only [hm, hd, Except.mapError] at h
                cases h
                exact ⟨raw, hm, hacc raw value hd⟩
            | error e => simp [hm, hd, Except.mapError] at h
        | none => simp [hm] at h
    | null => simp [field] at h
    | bool b => simp [field] at h
    | num n => simp [field] at h
    | str s => simp [field] at h
    | arr a => simp [field] at h
  · -- A decoded element keeps the array and element it came from.
    intro α decode accepts hacc i j value h
    cases j with
    | arr values =>
        simp only [index] at h
        cases hi : values[i]? with
        | some raw =>
            cases hd : decode raw with
            | ok v =>
                simp only [hi, hd, Except.mapError] at h
                cases h
                exact ⟨raw, hi, hacc raw value hd⟩
            | error e => simp [hi, hd, Except.mapError] at h
        | none => simp [hi] at h
    | null => simp [index] at h
    | bool b => simp [index] at h
    | num n => simp [index] at h
    | str s => simp [index] at h
    | obj o => simp [index] at h
  · -- `nullable` maps `null` to `none` and any other value through the decoder.
    intro α decode accepts hacc j value h
    cases j with
    | null => simp_all [nullable, NullableShape]
    | num n =>
        simp [nullable] at h
        cases hd : decode (Json.num n) with
        | ok v =>
            simp [hd] at h
            cases h
            exact ⟨v, hacc _ _ hd, rfl⟩
        | error e => simp [hd, Except.map] at h
    | bool b =>
        simp [nullable] at h
        cases hd : decode (Json.bool b) with
        | ok v =>
            simp [hd] at h
            cases h
            exact ⟨v, hacc _ _ hd, rfl⟩
        | error e => simp [hd, Except.map] at h
    | str s =>
        simp [nullable] at h
        cases hd : decode (Json.str s) with
        | ok v =>
            simp [hd] at h
            cases h
            exact ⟨v, hacc _ _ hd, rfl⟩
        | error e => simp [hd, Except.map] at h
    | arr a =>
        simp [nullable] at h
        cases hd : decode (Json.arr a) with
        | ok v =>
            simp [hd] at h
            cases h
            exact ⟨v, hacc _ _ hd, rfl⟩
        | error e => simp [hd, Except.map] at h
    | obj o =>
        simp [nullable] at h
        cases hd : decode (Json.obj o) with
        | ok v =>
            simp [hd] at h
            cases h
            exact ⟨v, hacc _ _ hd, rfl⟩
        | error e => simp [hd, Except.map] at h
  · -- `nonNull` rejects `null` and decodes any other value unchanged.
    intro α decode accepts hacc j value h
    cases j with
    | null => simp [nonNull] at h
    | num n =>
        simp only [nonNull, NonNullShape] at h ⊢
        refine ⟨?_, hacc _ _ h⟩
        intro heq
        cases heq
    | bool b =>
        simp only [nonNull, NonNullShape] at h ⊢
        refine ⟨?_, hacc _ _ h⟩
        intro heq
        cases heq
    | str s =>
        simp only [nonNull, NonNullShape] at h ⊢
        refine ⟨?_, hacc _ _ h⟩
        intro heq
        cases heq
    | arr a =>
        simp only [nonNull, NonNullShape] at h ⊢
        refine ⟨?_, hacc _ _ h⟩
        intro heq
        cases heq
    | obj o =>
        simp only [nonNull, NonNullShape] at h ⊢
        refine ⟨?_, hacc _ _ h⟩
        intro heq
        cases heq
  · -- A successful envelope reflects its `data`, `errors`, and `extensions`.
    intro α decodeData accepts hacc json response h
    cases json with
    | obj kvs =>
        simp only [decodeResponse] at h
        split at h
        · simp at h
        · rename_i heqE
          split at h
          · simp at h
          · rename_i heqD
            cases h
            simp only [ResponseDecodeSound, member?]
            refine ⟨?_, ?_, ?_⟩
            · -- data
              cases hd : (Json.obj kvs).getObjVal? "data" with
              | error a =>
                  simp only [hd] at heqD ⊢
                  cases heqD
                  rfl
              | ok dv =>
                  cases dv with
                  | null =>
                      simp only [hd] at heqD ⊢
                      cases heqD
                      rfl
                  | num n =>
                      simp only [hd] at heqD ⊢
                      simp only [Except.map] at heqD
                      split at heqD
                      · simp at heqD
                      · rename_i hdv
                        cases heqD
                        exact ⟨_, hacc _ _ hdv, rfl⟩
                  | bool b =>
                      simp only [hd] at heqD ⊢
                      simp only [Except.map] at heqD
                      split at heqD
                      · simp at heqD
                      · rename_i hdv
                        cases heqD
                        exact ⟨_, hacc _ _ hdv, rfl⟩
                  | str s =>
                      simp only [hd] at heqD ⊢
                      simp only [Except.map] at heqD
                      split at heqD
                      · simp at heqD
                      · rename_i hdv
                        cases heqD
                        exact ⟨_, hacc _ _ hdv, rfl⟩
                  | arr a =>
                      simp only [hd] at heqD ⊢
                      simp only [Except.map] at heqD
                      split at heqD
                      · simp at heqD
                      · rename_i hdv
                        cases heqD
                        exact ⟨_, hacc _ _ hdv, rfl⟩
                  | obj o =>
                      simp only [hd] at heqD ⊢
                      simp only [Except.map] at heqD
                      split at heqD
                      · simp at heqD
                      · rename_i hdv
                        cases heqD
                        exact ⟨_, hacc _ _ hdv, rfl⟩
            · -- errors
              cases he : (Json.obj kvs).getObjVal? "errors" with
              | error a =>
                  simp only [he] at heqE ⊢
                  cases heqE
                  rfl
              | ok ev =>
                  simp only [he] at heqE ⊢
                  cases ha : ev.getArr? with
                  | error a => simp [ha] at heqE
                  | ok entries =>
                      simp only [ha] at heqE ⊢
                      exact ⟨entries, rfl, heqE⟩
            · -- extensions
              cases hx : (Json.obj kvs).getObjVal? "extensions" with
              | error a => simp [Except.toOption]
              | ok v => simp [Except.toOption]
    | null => simp [decodeResponse] at h
    | bool b => simp [decodeResponse] at h
    | num n => simp [decodeResponse] at h
    | str s => simp [decodeResponse] at h
    | arr a => simp [decodeResponse] at h

-- Witnesses: concrete, kernel-checked applications of the contract's fields.

example : StringShape (Json.str "hello") "hello" :=
  responseDecode_contract.asString_ok rfl

example : asString (Json.bool true) =
    .error { message := "expected a JSON string" } := rfl

example : ¬ StringShape (Json.bool true) "true" := by
  simp [StringShape]

example : ArrayShape (Json.arr #[Json.str "a"]) #[Json.str "a"] :=
  responseDecode_contract.asArray_ok rfl

example : asArray (Json.str "x") =
    .error { message := "array expected" } := rfl

example : ¬ ArrayShape (Json.str "x") #[] := by
  simp [ArrayShape]

example : BoolShape (Json.bool true) true :=
  responseDecode_contract.asBool_ok rfl

example : asBool (Json.str "x") =
    .error { message := "Bool expected" } := rfl

example : ¬ BoolShape (Json.str "x") true := by
  simp [BoolShape]

example : IntShape (Json.num 1) 1 :=
  responseDecode_contract.asInt_ok rfl

example : asInt (Json.str "x") =
    .error { message := "Integer expected" } := rfl

example : ¬ IntShape (Json.str "x") 0 := by
  simp [IntShape]

example : NatShape (Json.num 1) 1 :=
  responseDecode_contract.asNat_ok rfl

example : asNat (Json.num (Lean.JsonNumber.fromInt (-1))) =
    .error { message := "Natural number expected" } := rfl

example : ¬ NatShape (Json.num (Lean.JsonNumber.fromInt (-1))) 0 := by
  simp only [NatShape]
  have herr : (Json.num (Lean.JsonNumber.fromInt (-1))).getNat? =
      .error "Natural number expected" := rfl
  simp [herr]

example :
    FieldShape StringShape "name"
      (Json.mkObj [("name", Json.str "hello")]) "hello" :=
  responseDecode_contract.field_ok asString StringShape
    (fun _ _ h => responseDecode_contract.asString_ok h) "name" _ _ rfl

example : field "name" asString (Json.str "x") =
    .error { path := #[.field "name"],
             message := "expected an object at member name" } := rfl

example : ¬ FieldShape StringShape "name" (Json.str "x") "hello" := by
  simp [FieldShape]

example :
    IndexShape StringShape 1 (Json.arr #[Json.str "a", Json.str "b"]) "b" :=
  responseDecode_contract.index_ok asString StringShape
    (fun _ _ h => responseDecode_contract.asString_ok h) 1 _ _ rfl

example : index 1 asString (Json.str "x") =
    .error { path := #[.index 1],
             message := "expected an array at index 1" } := rfl

example : ¬ IndexShape StringShape 1 (Json.str "x") "b" := by
  simp [IndexShape]

example : NullableShape StringShape Json.null none :=
  responseDecode_contract.nullable_ok asString StringShape
    (fun _ _ h => responseDecode_contract.asString_ok h) Json.null none rfl

example : NullableShape StringShape (Json.str "hi") (some "hi") :=
  responseDecode_contract.nullable_ok asString StringShape
    (fun _ _ h => responseDecode_contract.asString_ok h) (Json.str "hi") (some "hi") rfl

example : NonNullShape StringShape (Json.str "hi") "hi" :=
  responseDecode_contract.nonNull_ok asString StringShape
    (fun _ _ h => responseDecode_contract.asString_ok h) (Json.str "hi") "hi" rfl

example : nonNull asString Json.null =
    .error { message := "expected a non-null value" } := rfl

example : ¬ NonNullShape StringShape Json.null "hi" := by
  simp [NonNullShape]

example :
    ResponseDecodeSound StringShape
      (Json.mkObj [("data", Json.str "hello"),
                   ("errors", Json.arr #[Json.mkObj [("message", Json.str "bad")]]),
                   ("extensions", Json.str "trace")])
      { data := .value "hello",
        errors := #[{ message := "bad" }],
        extensions := some (Json.str "trace") } :=
  responseDecode_contract.response_ok asString StringShape
    (fun _ _ h => responseDecode_contract.asString_ok h) _ _
    (by
      let o : Json := Json.obj (Std.TreeMap.Raw.ofList
        [("data", Json.str "hello"),
         ("errors", Json.arr #[Json.mkObj [("message", Json.str "bad")]]),
         ("extensions", Json.str "trace")] compare)
      change decodeResponse asString o =
        .ok { data := .value "hello",
              errors := #[{ message := "bad" }],
              extensions := some (Json.str "trace") }
      have h1 : o.getObjVal? "errors"
          = .ok (Json.arr #[Json.mkObj [("message", Json.str "bad")]]) := rfl
      have h2 : (Json.arr #[Json.mkObj [("message", Json.str "bad")]]).getArr?
          = .ok #[Json.mkObj [("message", Json.str "bad")]] := rfl
      have h3 : o.getObjVal? "data" = .ok (Json.str "hello") := rfl
      have h4 : o.getObjVal? "extensions" = .ok (Json.str "trace") := rfl
      unfold decodeResponse
      rw [h1]
      dsimp only
      rw [h2]
      dsimp only
      rw [h3]
      dsimp only
      rw [h4]
      dsimp only
      rw [Array.mapM_eq_mapM_toList]
      rfl)

example : decodeResponse asString Json.null =
    .error { message := "response is not an object" } := rfl

example : ¬ ResponseDecodeSound StringShape Json.null
    { data := .absent, errors := #[], extensions := none } := by
  simp [ResponseDecodeSound]

#print axioms GraphQL.Response.responseDecode_contract

end GraphQL.Response
