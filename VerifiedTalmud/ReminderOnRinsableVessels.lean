import VerifiedTalmud.Catalog
/-! 38a:11–15. In the rabbinic liquids rule at 38a:9 record exterior and interior in order. The asymmetry marks the rule’s status so sacred food need not be burned. The reply extends recognition to flat objects. For the flat objects under discussion the analogy to a sack cannot apply. Suitability for sitting supplies the treading route only outside earthenware. -/
namespace Talmud.ReminderOnRinsableVessels
open Catalog

def paragraph11 : List String := ["הלכך", "שויוה", "רבנן", "כטומאה", "דכלי", "חרס", "ולא", "שויוה", "רבנן", "כטומאה", "דאורייתא", "דנפשיה"]
def paragraph12 : List String := ["עבדו", "רבנן", "היכירא", "כי", "היכי", "דלא", "לישרוף", "עליה", "תרומה", "וקדשים", "אי", "הכי", "אין", "לו", "תוך", "נמי", "ליעביד", "נמי", "היכירא"]
def paragraph13 : List String := ["כיון", "דעבדו", "היכירא", "ביש", "לו", "תוך", "ידיע", "דאין", "לו", "תוך", "דרבנן"]
def paragraph14 : List String := ["ואין", "לו", "תוך", "בכלי", "שטף", "דאורייתא", "בר", "קבולי", "טומאה", "הוא", "דומיא", "דשק", "בעינן", "מה", "שק", "מיטלטל", "מלא", "וריקן", "אף", "כל", "מיטלטל", "מלא", "וריקן"]
def paragraph15 : List String := ["בהנך", "דחזו", "למדרסות", "אי", "הכי", "חרס", "נמי", "אין", "מדרס", "בכלי", "חרס"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15
def context38ap9 : List String := ["אי", "בטומאה", "דאורייתא", "ה\"נ", "הכא", "במאי", "עסקינן", "בטומאת", "משקין", "דרבנן", "דתנן", "כלי", "שנטמא", "אחוריו", "במשקין", "אחוריו", "טמאין", "תוכו", "אגנו", "אזנו", "וידיו", "טהורין", "נטמא", "תוכו", "כולו", "טמא"]
def affected (insideContact : Bool) := (true, insideContact)
def basis (holdsContents forSitting clay : Bool) := holdsContents || (forSitting && !clay)

theorem textualCase (inside : Bool) :
    ((words.drop 1).take 5 = ["שויוה", "רבנן", "כטומאה", "דכלי", "חרס"] ∧
     (words.drop 12).take 3 = ["עבדו", "רבנן", "היכירא"] ∧
     (words.drop 17).take 5 = ["דלא", "לישרוף", "עליה", "תרומה", "וקדשים"] ∧
     (words.drop 37).take 5 = ["ידיע", "דאין", "לו", "תוך", "דרבנן"]) ∧
    ((context38ap9.drop 15).take 11 = ["אחוריו", "טמאין", "תוכו", "אגנו", "אזנו", "וידיו", "טהורין", "נטמא", "תוכו", "כולו", "טמא"] ∧ ((affected inside).1 ≠ (affected inside).2 ↔ inside = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases inside <;> decide

theorem consequence (seat clay : Bool) :
    ((words.drop 52).take 3 = ["דומיא", "דשק", "בעינן"] ∧
     (words.drop 57).take 3 = ["מיטלטל", "מלא", "וריקן"] ∧
     (words.drop 65).take 3 = ["בהנך", "דחזו", "למדרסות"] ∧
     (words.drop 72).take 4 = ["אין", "מדרס", "בכלי", "חרס"]) ∧
    ((context38ap9.drop 15).take 11 = ["אחוריו", "טמאין", "תוכו", "אגנו", "אזנו", "וידיו", "טהורין", "נטמא", "תוכו", "כולו", "טמא"] ∧ (basis false seat clay = true ↔ seat = true ∧ clay = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases seat <;> cases clay <;> decide

end Talmud.ReminderOnRinsableVessels
