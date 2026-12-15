import VerifiedTalmud.Catalog
/-! 3a:21–22. Numbers stand for those who sinned under each court and the whole congregation; 30 and 30 of 100 together exceed half, though each alone does not. Not on the view that the court brings the offering, since that court has died; only on the view that the congregation brings it. The flags mark the two views. -/
namespace Talmud.TwoMinoritiesUnderTwoCourts
open Catalog

def paragraph21 : List String := ["איבעיא", "להו", "הורו", "ב\"ד", "שחלב", "מותר", "ועשו", "מיעוט", "הקהל", "ומת", "אותו", "ב\"ד", "ועמד", "ב\"ד", "אחר", "וחזרו", "והורו", "ועשו", "מיעוט", "אחר"]
def paragraph22 : List String := ["אליב'", "דמ\"ד", "ב\"ד", "מייתי", "לא", "תיבעי", "לך", "דהא", "ליתנהו", "אלא", "כי", "תיבעי", "לך", "אליבא", "דמ\"ד", "צבור", "מייתי", "מאי", "צבור", "הא", "קאי"]

def words : List String := paragraph21 ++ paragraph22
abbrev majority (first second congregation : Nat) : Bool := decide (congregation < 2 * (first + second))
abbrev askable (courtBrings congregationBrings : Bool) : Bool := congregationBrings && !courtBrings

theorem textualCase  :
    ((words.drop 17).take 3 = ["ועשו", "מיעוט", "אחר"]) ∧
    (majority 30 30 100 = true ∧ majority 30 0 100 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 33).take 4 = ["אליבא", "דמ\"ד", "צבור", "מייתי"]) ∧
    (askable false true = true ∧ askable true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TwoMinoritiesUnderTwoCourts
