import VerifiedTalmud.Catalog
/-! 29a:22. The Rabbis distinguish verbal recognition of the firstborn from assigning it to another offering. Hold its existing sanctity fixed. Rabbi Yishmael at 29a:23 invokes sanctity from birth. Compare the speech requirement alone, holding the ban on redirection fixed. -/
namespace Talmud.FirstbornStatusAndTheSpokenDuty
open Catalog

def words : List String := ["גמ׳", "ורבנן", "{ויקרא", "כז", "}", "אל", "תקדיש", "מיבעי", "ליה", "ללאו", "תקדיש", "מיבעי", "ליה", "לכדתניא", "מנין", "לנולד", "בכור", "בעדרו", "שמצוה", "להקדישו", "שנאמר", "(דברים", "טו,", "יט)", "הזכר", "תקדיש"]

def context29ap23 : List String := ["ורבי", "ישמעאל", "אי", "לא", "מקדיש", "ליה", "לא", "קדוש", "קדושתו", "מרחם", "הוה", "וכיון", "דכי", "לא", "מקדיש", "ליה", "קדוש", "לא", "צריך", "לאקדושיה:"]
abbrev compliant2032 (requireSpeech spoken redirected : Bool) := (!requireSpeech || spoken) && !redirected
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context29ap23.drop 0).take 2 = ["ורבי", "ישמעאל"]) else
  false

theorem textualCase (s r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 5 = ["אל", "תקדיש", "מיבעי", "ליה", "ללאו"] ∧
     (words.drop 18).take 2 = ["שמצוה", "להקדישו"]) ∧
    (compliant2032 true s r = true ↔ s = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (s r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 6 = ["מנין", "לנולד", "בכור", "בעדרו", "שמצוה", "להקדישו"]) ∧
    (compliant2032 true s r ≠ compliant2032 false s r ↔ s = false ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

end Talmud.FirstbornStatusAndTheSpokenDuty
