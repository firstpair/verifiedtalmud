import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 68a:4-6. Abaye substitutes habituation for unusual processing in explaining the distinction between new grain and leaven.
MODEL: Compare only the candidate reasons for caution, before Rava’s challenge about the Rabbis.
-/
namespace Talmud.FamiliarityDecree
open Catalog

def test (v : Person) (unusual familiar : Prop) := (v=«abaye» ∧ familiar) ∨ (v≠«abaye» ∧ ¬unusual)

def attribution6 : List String := ["אמר", "רבא", "דר'", "יהודה", "אדר'", "יהודה", "קשיא", "דרבנן", "אדרבנן", "לא", "קשיא"]

def participant (p : Person) : Bool :=
  if p = «rava» then decide ((attribution6.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution6.drop 2).take 2 = ["דר'", "יהודה"]) else
  false

theorem separate (u f : Prop) :
    (participant «rava» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (¬u ∧ ¬test «abaye» u f ↔ ¬u ∧ ¬f) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem independence (u w f : Prop) :
    (participant «rava» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((test «abaye» u f ↔ test «abaye» w f) ∧ ((test «abaye» u f ↔ ¬u) ↔ (f ↔ ¬u))) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.FamiliarityDecree
