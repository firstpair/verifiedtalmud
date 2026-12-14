import VerifiedTalmud.Catalog
/-! 92b:19–20. The first flag marks blood that stays fit when collected, the second Rabbi Akiva’s rule that blood once fit and then disqualified still requires laundering. Levi asked whether blood sprayed from one garment to another requires laundering; if neither held, it would not. The flags are as above. It requires laundering either way: if collected blood is fit, it is fit; if not, he follows Rabbi Akiva. Rabbi Yehuda HaNasi answers but is not named in the Hebrew. -/
namespace Talmud.SprayedFromGarmentToGarment
open Catalog

def paragraph19 : List String := ["בעא", "מיניה", "לוי", "ניתז", "מבגד", "לבגד", "מהו", "מבגד", "קמא", "אידחי", "ליה", "לכיבוס", "או", "דלמא", "לא"]
def paragraph20 : List String := ["א\"ל", "זו", "שאלה", "טעון", "כיבוס", "ממה", "נפשך", "אי", "אוספו", "וכשר", "הא", "כשר", "ואי", "אוספו", "ופסול", "אנא", "כרבי", "עקיבא", "ס\"ל", "דאמר", "היתה", "לו", "שעת", "הכושר", "ונפסלה", "דמה", "טעון", "כיבוס"]

def words : List String := paragraph19 ++ paragraph20
abbrev launder (collectedFit akivaRule : Bool) := collectedFit || akivaRule

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 0).take 3 = ["בעא", "מיניה", "לוי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 31).take 3 = ["כרבי", "עקיבא", "ס\"ל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 4 = ["ניתז", "מבגד", "לבגד", "מהו"]) ∧
    (launder false false = false ∧ launder c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 4 = ["טעון", "כיבוס", "ממה", "נפשך"]) ∧
    (launder true a = true ∧ launder false true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SprayedFromGarmentToGarment
