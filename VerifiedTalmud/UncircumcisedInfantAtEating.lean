import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 71b:5–6. While the parents were imprisoned the circumcision was not due at the time of preparation. The second flag says it became due before the eating. Rav Kahana son of Rav Neḥemya gives the case of a tumtum found to be male between preparation and eating. -/
namespace Talmud.UncircumcisedInfantAtEating
open Catalog

def paragraph5 : List String := ["רבא", "אמר", "כגון", "שהיו", "אביו", "ואמו", "חבושין", "בבית", "האסורין"]
def paragraph6 : List String := ["רב", "כהנא", "בריה", "דרב", "נחמיה", "אמר", "כגון", "טומטום", "שנקרע", "ונמצא", "זכר", "ביני", "וביני"]

def words : List String := paragraph5 ++ paragraph6
abbrev barsEatingOnly (dueAtPreparation dueAtEating : Bool) := !dueAtPreparation && dueAtEating

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "כגון"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-b-rav-nehemyah» then decide ((paragraph6.drop 0).take 5 = ["רב", "כהנא", "בריה", "דרב", "נחמיה"]) else
  false

theorem textualCase (e : Bool) :
    (participant «rav-kahana-b-rav-nehemyah» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 3).take 6 = ["שהיו", "אביו", "ואמו", "חבושין", "בבית", "האסורין"]) ∧
    (barsEatingOnly false e = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p : Bool) :
    (participant «rav-kahana-b-rav-nehemyah» = true) ∧
    ((inPassage «rava» = true ∧
     (words.drop 16).take 6 = ["טומטום", "שנקרע", "ונמצא", "זכר", "ביני", "וביני"]) ∧
    (barsEatingOnly p true = true ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UncircumcisedInfantAtEating
