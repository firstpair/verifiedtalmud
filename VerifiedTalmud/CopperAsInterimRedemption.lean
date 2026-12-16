import VerifiedTalmud.Catalog
/-! 56a:1. The procedure requires reconversion to silver even under duress. The inference concerns definite second tithe. With reconversion assured, duress is decisive. -/
namespace Talmud.CopperAsInterimRedemption
open Catalog

def words : List String := ["מפני", "שאמרו", "מחללין", "אותו", "כסף", "על", "נחשת", "מדוחק", "לא", "שיקיים", "כן", "אלא", "שחוזר", "ומחללן", "על", "הכסף", "קתני", "מיהת", "מחללין", "מדוחק", "מדוחק", "אין", "שלא", "מדוחק", "לא"]

abbrev valid511 (pressure backToSilver : Bool) := pressure && backToSilver

theorem textualCase (d : Bool) :
    ((words.drop 11).take 5 = ["אלא", "שחוזר", "ומחללן", "על", "הכסף"]) ∧
    (valid511 d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    ((words.drop 20).take 5 = ["מדוחק", "אין", "שלא", "מדוחק", "לא"]) ∧
    (valid511 d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CopperAsInterimRedemption
