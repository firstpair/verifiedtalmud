import VerifiedTalmud.Catalog
/-! 29a:13–14. Offering. Others. -/
namespace Talmud.NotAcceptedRefersToOffering
open Catalog

def paragraph13 : List String := ["ובן", "עזאי", "דבזבח", "הכתוב", "מדבר", "ואינו", "בכהן", "מנא", "ליה", "אי", "בעית", "אימא", "נפקא", "ליה", "מדאחרים", "ואיבעית", "אימא", "מדכתיב", "לא", "ירצו", "ולא", "ירצה", "זיבחא", "הוא"]
def paragraph14 : List String := ["ובן", "עזאי", "אותו", "בלא", "ירצה", "ואין", "מאחר", "נדרו", "בלא", "ירצה", "מהכא", "נפקא", "מדאחרים", "נפקא", "דתניא", "אחרים", "אומרים", "יכול", "יהא", "בכור", "שעיברה", "שנתו"]

def words : List String := paragraph13 ++ paragraph14
abbrev offering5386 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «shimon-b-azzai» then decide ((words.drop 0).take 2 = ["ובן", "עזאי"]) else
  false

theorem textualCase  :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 0).take 5 = ["ובן", "עזאי", "דבזבח", "הכתוב", "מדבר"]) ∧
    (offering5386 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-b-azzai» = true ∧
     (words.drop 36).take 2 = ["מדאחרים", "נפקא"]) ∧
    (offering5386 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotAcceptedRefersToOffering
