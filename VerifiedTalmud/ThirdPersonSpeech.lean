import VerifiedTalmud.Catalog

namespace Talmud.ThirdPersonSpeech
open Catalog
set_option autoImplicit false

/- Distinguish a possessive reference by name from the use of
   a first-person pronoun. Zillah is one of those addressed. -/
def exampleOf (speaker hearer : Person) (namedReference : Person → Person → Person → Prop) :=
  speaker = «lemekh1» ∧ hearer = «zillah» ∧ namedReference speaker hearer speaker

theorem counterexample (namedReference : Person → Person → Person → Prop)
    (e : exampleOf «lemekh1» «zillah» namedReference) :
    ¬∀ x a y, namedReference x a y → x ≠ y :=
  fun f => f _ _ _ e.2.2 rfl

theorem no_unique_parse (other : Person) (h : other ≠ «lemekh1») :
    ∃ relation : Person → Person → Person → Prop, exampleOf «lemekh1» «zillah» relation ∧
      relation «lemekh1» «zillah» other ∧ ¬∀ x a y, relation x a y → x = y := by
  refine ⟨fun x a y => a = «zillah» ∧ x = «lemekh1» ∧ (y = x ∨ y = other),
    ⟨rfl,rfl,rfl,rfl,.inl rfl⟩,⟨rfl,rfl,.inr rfl⟩,?_⟩
  exact fun f => h (f _ _ _ ⟨rfl,rfl,.inr rfl⟩).symm

end Talmud.ThirdPersonSpeech
