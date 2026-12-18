import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 53a:9. Shmuel is credited with eight cups. Abaye is credited with eight eggs or on another account four.
MODEL: Compare counts in these two performances only, retaining both versions of Abaye’s number.
-/
namespace Talmud.AbayeEggCountVariants
open Catalog

def test (v : Person) (count : Nat) := v=«shmuel-(amora)» ∧ count=8 ∨ v=«abaye» ∧ (count=8 ∨ count=4)

def attribution9 : List String := ["לוי", "הוה", "מטייל", "קמיה", "דרבי", "בתמני", "סכיני", "שמואל", "קמיה", "שבור", "מלכא", "בתמניא", "מזגי", "חמרא", "אביי", "קמיה", "(דרבא)", "בתמניא", "ביעי", "ואמרי", "לה", "בארבעה", "ביעי"]

def participant (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((attribution9.drop 0).take 1 = ["לוי"]) else
  if p = «rabi» then decide ((attribution9.drop 4).take 1 = ["דרבי"]) else
  if p = «king-shapur» then decide ((attribution9.drop 9).take 2 = ["שבור", "מלכא"]) else
  if p = «rava» then decide ((attribution9.drop 16).take 1 = ["(דרבא)"]) else
  false

theorem criterion (s a : Nat) (_h : test «shmuel-(amora)» s) (_k : test «abaye» a) :
    (participant «levi-b-sisi» = true ∧
     participant «rabi» = true ∧
     participant «king-shapur» = true ∧
     participant «rava» = true) ∧
    (s=a ∨ s=2*a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«abaye»] at * <;> grind

theorem boundary (s a : Nat) (_h : test «shmuel-(amora)» s) (_k : test «abaye» a) :
    (participant «levi-b-sisi» = true ∧
     participant «rabi» = true ∧
     participant «king-shapur» = true ∧
     participant «rava» = true) ∧
    (s+a<16 ↔ s-a=4) := by
  refine ⟨by decide, ?_⟩
  simp [test,«shmuel-(amora)»,«abaye»] at * <;> grind

end Talmud.AbayeEggCountVariants
