import VerifiedTalmud.Catalog
/-! 26a:22–23. The Nasi is not subject to the offering for hearing an oath, while the individual is. The first flag is a feature unique to the source; the second that the target lacks it. The community also differs from the Nasi in his offering, so the derivation is refuted too; a shared feature would not refute it. -/
namespace Talmud.IndividualNotFromTheNasi
open Catalog

def paragraph22 : List String := ["יחיד", "מנשיא", "לא", "אתי", "דאיכא", "למיפרך", "מה", "לנשיא", "שכן", "אין", "בשמיעת", "קול", "תאמר", "ביחיד", "שכן", "ישנו", "בשמיעת", "קול"]
def paragraph23 : List String := ["וצבור", "מנשיא", "לא", "אתי", "דאיכא", "למיפרך", "מה", "לנשיא", "שכן", "בקרבנו", "נקבה"]

def words : List String := paragraph22 ++ paragraph23
abbrev refuted (sourceUnique targetLacks : Bool) := sourceUnique && targetLacks

theorem textualCase (t : Bool) :
    ((words.drop 6).take 6 = ["מה", "לנשיא", "שכן", "אין", "בשמיעת", "קול"]) ∧
    (refuted true true = true ∧ refuted false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (u : Bool) :
    ((words.drop 18).take 4 = ["וצבור", "מנשיא", "לא", "אתי"]) ∧
    (refuted u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.IndividualNotFromTheNasi
