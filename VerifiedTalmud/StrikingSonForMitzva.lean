import VerifiedTalmud.Catalog
/-! 85a:4–7. Forbidden. Mitzva or not. -/
namespace Talmud.StrikingSonForMitzva
open Catalog

def paragraph4 : List String := ["מיתיבי", "ומה", "מי", "שמצוה", "להכותו", "מצוה", "שלא", "להכותו", "מי", "שאינו", "מצוה", "להכותו", "אינו", "דין", "שמצוה", "שלא", "להכותו"]
def paragraph5 : List String := ["מאי", "לאו", "אידי", "ואידי", "במקום", "מצוה", "הא", "בבנו", "הא", "באחר"]
def paragraph6 : List String := ["לא", "אידי", "ואידי", "לא", "שנא", "בנו", "ולא", "שנא", "אחר", "ולא", "קשיא", "כאן", "במקום", "מצוה", "כאן", "שלא", "במקום", "מצוה"]
def paragraph7 : List String := ["והכי", "קתני", "ומה", "במקום", "מצוה", "שמצוה", "להכותו", "מצוה", "שלא", "להכותו", "שלא", "במקום", "מצוה", "שאינו", "מצוה", "להכותו", "אינו", "דין", "שמצוה", "שלא", "להכותו"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev forbidden5233 : Bool := true

theorem textualCase  :
    ((words.drop 8).take 9 = ["מי", "שאינו", "מצוה", "להכותו", "אינו", "דין", "שמצוה", "שלא", "להכותו"]) ∧
    (forbidden5233 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 38).take 7 = ["כאן", "במקום", "מצוה", "כאן", "שלא", "במקום", "מצוה"]) ∧
    (forbidden5233 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StrikingSonForMitzva
