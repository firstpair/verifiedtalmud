import VerifiedTalmud.Catalog
/-! 4b:10–11. He surrounds him on three sides; the inference concerns the next one. The first tanna assesses by the cheap price of reeds and Rabbi Yose by what was actually spent. Rabbi Yose is not linked. -/
namespace Talmud.FencingTheFourthSide
open Catalog

def paragraph10 : List String := ["תנן", "המקיף", "את", "חבירו", "משלש", "רוחותיו", "וגדר", "את", "הראשונה", "ואת", "השניה", "ואת", "השלישית", "אין", "מחייבין", "אותו", "הא", "רביעית", "מחייבין", "אותו", "אימא", "סיפא", "רבי", "יוסי", "אומר", "אם", "עמד", "וגדר", "את", "הרביעית", "מגלגלין", "עליו", "את", "הכל"]
def paragraph11 : List String := ["בשלמא", "לרב", "הונא", "דאמר", "הכל", "לפי", "מה", "שגדר", "בה", "היינו", "דאיכא", "בין", "ת\"ק", "ורבי", "יוסי", "ת\"ק", "סבר", "הכל", "לפי", "דמי", "קנים", "בזול", "אין", "ומה", "שגדר", "לא", "ורבי", "יוסי", "סבר", "הכל", "לפי", "מה", "שגדר"]

def words : List String := paragraph10 ++ paragraph11
abbrev differ (firstTannaByActualCost yoseByActualCost : Bool) := firstTannaByActualCost != yoseByActualCost

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 35).take 3 = ["לרב", "הונא", "דאמר"]) else
  false

theorem textualCase (sides : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 1).take 5 = ["המקיף", "את", "חבירו", "משלש", "רוחותיו"]) ∧
    (sides = 3 → sides + 1 = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (y : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 38).take 4 = ["הכל", "לפי", "מה", "שגדר"]) ∧
    (differ false y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.FencingTheFourthSide
