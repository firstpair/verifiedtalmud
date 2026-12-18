import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.HusbandWhoEntersTheSanctuary
/-! 15a:10. In Rabbi Yehuda son of Rabban Yohanan ben Zakkai’s case, turn off retrospective impurity as at 15a:9. Model the second suggested source of ritual impurity independently. Read the reply as stipulating the absence of the second ground in this case. Hold contact fixed and vary the earlier rule. -/
namespace Talmud.AnIndependentGroundForTheObjection
open Catalog

def words : List String := ["ותיפוק", "ליה", "דהוה", "בעל", "קרי", "בשלא", "גמר", "ביאתו"]

abbrev bars1691 (retro contact separate : Bool) := Talmud.HusbandWhoEntersTheSanctuary.husbandImpure retro contact || separate
def inPassage (p : Person) : Bool := [«rabbi-yehudah-b-rabban-yohanan-b-zakkai»].contains p

theorem textualCase (c s : Bool) :
    (inPassage «rabbi-yehudah-b-rabban-yohanan-b-zakkai» = true ∧
     (words.drop 0).take 5 = ["ותיפוק", "ליה", "דהוה", "בעל", "קרי"]) ∧
    (bars1691 false c s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rabbi-yehudah-b-rabban-yohanan-b-zakkai» = true ∧
     (words.drop 5).take 3 = ["בשלא", "גמר", "ביאתו"]) ∧
    (bars1691 r c true ≠ bars1691 r c false ↔ r = false ∨ c = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.AnIndependentGroundForTheObjection
