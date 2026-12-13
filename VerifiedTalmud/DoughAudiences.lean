import VerifiedTalmud.Catalog

namespace Talmud.DoughAudiences
open Catalog

/- SOURCE: Beitzah 38a:9.
MODELING: Keep the two alternative trios as whole lists. Abba addresses the group and is not counted in it. The question of nullification is common to both versions. -/

def possible (xs : List Person) :=
  xs = [«rabbi-yochanan-b-napacha», «rabbi-hanina-b-pappa1», «rav-zera»] ∨
  xs = [«rabbi-abahu», «rabbi-shimon-b-pazzi», «rabbi-yitzhak-nappaha»]

theorem correlation (xs : List Person) (h : possible xs) :
    («rabbi-hanina-b-pappa1» ∈ xs ↔ «rav-zera» ∈ xs) ∧
    («rabbi-abahu» ∈ xs ↔ «rabbi-hanina-b-pappa1» ∉ xs) := by
  rcases h with rfl | rfl <;> decide

theorem noCommon :
    ¬∃ p, ∀ xs, possible xs → p ∈ xs := by
  rintro ⟨p,h⟩
  have a := h _ (Or.inl rfl)
  have b := h _ (Or.inr rfl)
  simp at a
  rcases a with rfl | rfl | rfl <;> revert b <;> decide

end Talmud.DoughAudiences
