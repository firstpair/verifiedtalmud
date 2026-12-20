import VerifiedTalmud.Catalog
/-! 7a:11. Model Rav Ashi’s reading of the two clauses with the ordinary festival limit on a garden and full building in the courtyard. Compare the stated settings separately. Keep Rav Ḥisda’s two types of wall separate. The seventh-year garden shares the full repair outcome with either courtyard case despite that appearance. This says nothing about guarding fruit itself. -/
namespace Talmud.WhichWallDuringTheSeventhYear
open Catalog

def words : List String := ["דהיכא", "אילימא", "דחצר", "צריכא", "למימר", "אלא", "לאו", "דגינה", "ואע\"ג", "דמיחזי", "כמאן", "דעביד", "נטירותא", "לפירי", "שמע", "מינה:"]
def context7ap10 : List String := ["אמר", "רב", "אשי", "מתניתין", "נמי", "דיקא", "דקתני", "ובשביעית", "בונה", "כדרכו"]
def context7ap5 : List String := ["במתניתא", "תנא", "צר", "בצרור", "ואינו", "טח", "בטיט", "אמר", "רב", "חסדא", "לא", "שנו", "אלא", "כותל", "הגינה", "אבל", "כותל", "החצר", "בונה", "כדרכו"]


def fullRepair (courtyard seventh : Bool) := courtyard || seventh

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context7ap10.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rav-chisda» then decide ((context7ap5.drop 7).take 3 = ["אמר", "רב", "חסדא"]) else
  false

theorem informative (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context7ap10.drop 7).take 3 = ["ובשביעית", "בונה", "כדרכו"] ∧
     (words.drop 1).take 7 = ["אילימא", "דחצר", "צריכא", "למימר", "אלא", "לאו", "דגינה"]) ∧
    (fullRepair c true ≠ fullRepair c false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem appearance (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 8).take 8 = ["ואע\"ג", "דמיחזי", "כמאן", "דעביד", "נטירותא", "לפירי", "שמע", "מינה:"]) ∧
    (fullRepair false true = fullRepair true s ∧ fullRepair false false ≠ fullRepair true s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhichWallDuringTheSeventhYear
