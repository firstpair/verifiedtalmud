import VerifiedTalmud.Catalog
/-! 93a:11. Compare the scope of Levi’s request with the scriptural prohibition reported in Rav’s name. No claim about additional rabbinic restrictions. -/
namespace Talmud.LeviSpleen
open Catalog

def scopeRequest (speaker : Person) (upper lower : Prop) :=
  (speaker = «levi-b-rav-huna-b-rav-chiya» ∧ (upper ∨ lower)) ∨ (speaker = «rav» ∧ upper)

theorem includesUpper (u l : Prop) : scopeRequest «rav» u l → scopeRequest «levi-b-rav-huna-b-rav-chiya» u l := by
  rintro (⟨_,a⟩ | ⟨_,a⟩)
  · exact .inl ⟨rfl,a⟩
  · exact .inl ⟨rfl,.inl a⟩

theorem beyond (u l : Prop) :
    scopeRequest «levi-b-rav-huna-b-rav-chiya» u l ∧ ¬ scopeRequest «rav» u l ↔ l ∧ ¬ u := by
  have h : «rav» ≠ «levi-b-rav-huna-b-rav-chiya» := by decide
  unfold scopeRequest
  grind

end Talmud.LeviSpleen
