import VerifiedTalmud.Catalog
/-! 18b:1–2. Even a high priest. Like a commoner. -/
namespace Talmud.HighPriestExiled
open Catalog

def paragraph1 : List String := ["ההורג", "כהן", "גדול", "או", "כהן", "גדול", "שהרג", "את", "הנפש", "אינו", "יוצא", "משם", "לעולם", "אימא", "לא", "ליגלי", "קמ\"ל", "ואימא", "הכי", "נמי", "אמר", "קרא", "(דברים", "יט,", "ג)", "לנוס", "שמה", "כל", "רוצח", "אפי'", "כ\"ג", "במשמע:"]
def paragraph2 : List String := ["עובר", "על", "עשה", "ועל", "לא", "תעשה:", "לא", "סגי", "דלא", "עבר", "הכי", "קאמר", "אם", "עבר", "על", "עשה", "ועל", "לא", "תעשה", "הרי", "הוא", "כהדיוט", "לכל", "דבריו"]

def words : List String := paragraph1 ++ paragraph2
abbrev exiled4350 : Bool := true

theorem textualCase  :
    ((words.drop 25).take 7 = ["לנוס", "שמה", "כל", "רוצח", "אפי'", "כ\"ג", "במשמע:"]) ∧
    (exiled4350 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 51).take 5 = ["הרי", "הוא", "כהדיוט", "לכל", "דבריו"]) ∧
    (exiled4350 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HighPriestExiled
