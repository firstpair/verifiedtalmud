import VerifiedTalmud.Catalog
/-! 23a:12–13. The first flag says neither had its handful taken, the second that a handful can still be taken from each on its own. Two unhandled offerings are fit only then. The first flag says its handful had been taken, the second that it was burned. Only the one whose handful was taken counts. -/
namespace Talmud.TwoMealOfferingsMixedTogether
open Catalog

def paragraph12 : List String := ["מתני׳", "שתי", "מנחות", "שלא", "נקמצו", "ונתערבו", "זו", "בזו", "אם", "יכול", "לקמוץ", "מזו", "בפני", "עצמה", "ומזו", "בפני", "עצמה", "כשירות", "ואם", "לאו", "פסולות"]
def paragraph13 : List String := ["קומץ", "שנתערב", "במנחה", "שלא", "נקמצה", "לא", "יקטיר", "ואם", "הקטיר", "זו", "שנקמצה", "עולה", "לבעלים", "וזו", "שלא", "נקמצה", "לא", "עולה", "לבעלים"]

def words : List String := paragraph12 ++ paragraph13
abbrev fitAfterMixing (bothUnhandled separable : Bool) : Bool := !bothUnhandled || separable
abbrev countsForOwner (handfulTaken burned : Bool) : Bool := handfulTaken && burned

theorem textualCase  :
    ((words.drop 8).take 13 = ["אם", "יכול", "לקמוץ", "מזו", "בפני", "עצמה", "ומזו", "בפני", "עצמה", "כשירות", "ואם", "לאו", "פסולות"]) ∧
    (fitAfterMixing true true = true ∧ fitAfterMixing true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 30).take 10 = ["זו", "שנקמצה", "עולה", "לבעלים", "וזו", "שלא", "נקמצה", "לא", "עולה", "לבעלים"]) ∧
    (countsForOwner a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoMealOfferingsMixedTogether
