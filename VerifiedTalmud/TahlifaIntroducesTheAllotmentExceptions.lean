import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.ExceptionsToTheAnnualAllotment
/-! 15b:21. Rav Taḥlifa is the teacher and Ravnai Ḥoza’a identifies his brother. The continuation at 16a:1 lists Shabbat, festivals and children’s Torah study. The test follows the scope of the teaching on 16a. It records categories only. -/
namespace Talmud.TahlifaIntroducesTheAllotmentExceptions
open Catalog

def words : List String := ["תני", "רב", "תחליפא", "אחוה", "דרבנאי", "חוזאה"]

abbrev varies1356 := Talmud.ExceptionsToTheAnnualAllotment.adjusts
abbrev kin1356 := («rebbi-tahlifa»,«ravnai-hozaa»)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-tahlifa» then decide ((words.drop 1).take 2 = ["רב", "תחליפא"]) else
  if p = «ravnai-hozaa» then decide ((words.drop 4).take 2 = ["דרבנאי", "חוזאה"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-tahlifa» = true ∧
     inPassage «ravnai-hozaa» = true ∧
     (words.drop 0).take 6 = ["תני", "רב", "תחליפא", "אחוה", "דרבנאי", "חוזאה"]) ∧
    (kin1356.1 ≠ kin1356.2 ∧ varies1356 true false false = true ∧ varies1356 false true false = true ∧ varies1356 false false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s f t : Bool) :
    (inPassage «rebbi-tahlifa» = true ∧
     inPassage «ravnai-hozaa» = true ∧
     (words.drop 1).take 2 = ["רב", "תחליפא"]) ∧
    (varies1356 s f t = false ↔ s = false ∧ f = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> cases t <;> decide

end Talmud.TahlifaIntroducesTheAllotmentExceptions
