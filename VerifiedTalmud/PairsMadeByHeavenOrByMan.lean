import VerifiedTalmud.Catalog
/-! 110b:7–8. Plates and loaves, and anything finished by human hands, are not subject to the danger of pairs; what heaven finishes is, among foods. The first flag is that the thing is finished by heaven; the second that it is food. A shop, a man who changes his mind, a guest and a woman are not subject to pairs; none of them is a food finished by heaven. -/
namespace Talmud.PairsMadeByHeavenOrByMan
open Catalog

def paragraph7 : List String := ["אמר", "רב", "עוירא", "קערות", "וככרות", "אין", "בהם", "משום", "זוגות", "כללא", "דמילתא", "כל", "שגמרו", "בידי", "אדם", "אין", "בהן", "משום", "זוגות", "גמרו", "בידי", "שמים", "במילי", "מיני", "דמיכל", "חיישינן"]
def paragraph8 : List String := ["חנות", "אין", "בהן", "משום", "זוגות", "נמלך", "אין", "בהן", "משום", "זוגות", "אורח", "אין", "בו", "משום", "זוגות", "אשה", "אין", "בה", "משום", "זוגות", "ואי", "אשה", "חשובה", "חיישינן"]

def words : List String := paragraph7 ++ paragraph8
abbrev pairDanger (finishedByHeaven isFood : Bool) := finishedByHeaven && isFood

def inPassage (p : Person) : Bool :=
  if p = «rav-avira» then decide ((words.drop 0).take 3 = ["אמר", "רב", "עוירא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-avira» = true ∧
     (words.drop 11).take 8 = ["כל", "שגמרו", "בידי", "אדם", "אין", "בהן", "משום", "זוגות"]) ∧
    (pairDanger false f = false ∧ pairDanger true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-avira» = true ∧
     (words.drop 26).take 5 = ["חנות", "אין", "בהן", "משום", "זוגות"]) ∧
    (pairDanger h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.PairsMadeByHeavenOrByMan
