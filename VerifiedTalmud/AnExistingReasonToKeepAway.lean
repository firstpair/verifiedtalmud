import VerifiedTalmud.Catalog
/-! 88a:3. Hold the underlying concern constant and model the stated tendency to keep away as removing the need for an additional safeguard. The two applications differ whenever the underlying concern is present. Test the text’s stated rationale with a Boolean model of the safeguard. For a fixed concern, omitting the decree has a consequence precisely in the case where approach would occur. This is a comparison of the two rulings. -/
namespace Talmud.AnExistingReasonToKeepAway
open Catalog

def words : List String := ["מאי", "שנא", "זב", "דגזרו", "ביה", "רבנן", "ומאי", "שנא", "מת", "דלא", "גזרו", "ביה", "רבנן", "זב", "דלא", "בדילי", "אינשי", "מיניה", "גזרו", "ביה", "רבנן", "מת", "דבדילי", "אינשי", "מיניה", "לא", "גזרו", "ביה", "רבנן:"]
def context88ap2 : List String := ["מאי", "קלין", "ומאי", "חמורין", "מאי", "לאו", "קלין", "שרץ", "וזב", "וחמורין", "מת", "לא", "קלין", "שרץ", "וחמורין", "זב"]
def context87bp10 : List String := ["תנן", "התם", "כל", "משקה", "המת", "טהורין", "חוץ", "מדמו", "וכל", "מראה", "אדמומית", "שבו", "מטמאין", "באהל", "ומשקה", "המת", "טהורין", "ורמינהו", "משקה", "טבול", "יום", "(משקין", "היוצאין", "ממנו)", "כמשקין", "שנוגע", "בהן"]


def guardRule (wouldApproach concern : Bool) := wouldApproach && concern
def unguarded (approach decree : Bool) := approach && !decree

theorem contrast (concern : Bool) :
    ((context88ap2.drop 11).take 5 = ["לא", "קלין", "שרץ", "וחמורין", "זב"] ∧
     (context87bp10.drop 2).take 6 = ["כל", "משקה", "המת", "טהורין", "חוץ", "מדמו"] ∧
     (words.drop 13).take 8 = ["זב", "דלא", "בדילי", "אינשי", "מיניה", "גזרו", "ביה", "רבנן"] ∧
     (words.drop 21).take 8 = ["מת", "דבדילי", "אינשי", "מיניה", "לא", "גזרו", "ביה", "רבנן:"]) ∧
    ((guardRule true concern ≠ guardRule false concern ↔ concern = true) ∧ guardRule false concern = false) := by
  refine ⟨by decide, ?_⟩
  cases concern <;> decide

theorem minimality (approach : Bool) :
    ((context88ap2.drop 11).take 5 = ["לא", "קלין", "שרץ", "וחמורין", "זב"] ∧
     (words.drop 0).take 13 = ["מאי", "שנא", "זב", "דגזרו", "ביה", "רבנן", "ומאי", "שנא", "מת", "דלא", "גזרו", "ביה", "רבנן"]) ∧
    (unguarded approach (guardRule approach true) = false ∧ (unguarded approach false ≠ unguarded approach true ↔ approach = true)) := by
  refine ⟨by decide, ?_⟩
  cases approach <;> decide

end Talmud.AnExistingReasonToKeepAway
