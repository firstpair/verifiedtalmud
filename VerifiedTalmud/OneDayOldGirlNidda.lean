import VerifiedTalmud.Catalog
/-! 44a:1–2. Full groom. And a woman. -/
namespace Talmud.OneDayOldGirlNidda
open Catalog

def paragraph1 : List String := ["ונוחל", "ומנחיל", "וההורגו", "חייב", "והרי", "הוא", "לאביו", "ולאמו", "ולכל", "קרוביו", "כחתן", "שלם"]
def paragraph2 : List String := ["גמ׳", "מנהני", "מילי", "דת\"ר", "אשה", "אין", "לי", "אלא", "אשה", "בת", "יום", "אחד", "לנדה", "מנין", "ת\"ל", "ואשה"]

def words : List String := paragraph1 ++ paragraph2
abbrev nidda4836 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 8 = ["והרי", "הוא", "לאביו", "ולאמו", "ולכל", "קרוביו", "כחתן", "שלם"]) ∧
    (nidda4836 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["בת", "יום", "אחד", "לנדה", "מנין", "ת\"ל", "ואשה"]) ∧
    (nidda4836 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneDayOldGirlNidda
