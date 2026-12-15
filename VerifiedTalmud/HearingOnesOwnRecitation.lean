import VerifiedTalmud.Catalog
/-! 13a:28–29. Track compliance with the instruction to hear one’s own words. No conclusion about retrospective validity under his view is assumed. Assume all other requirements. Distinguish discharge of the obligation from following the proposed audibility instruction. -/
namespace Talmud.HearingOnesOwnRecitation
open Catalog

def paragraph28 : List String := ["ולרבי", "נמי", "הא", "כתיב", "שמע", "ההוא", "מבעי", "ליה", "השמע", "לאזניך", "מה", "שאתה", "מוציא", "מפיך"]
def paragraph29 : List String := ["ורבנן", "סברי", "להו", "כמאן", "דאמר", "לא", "השמיע", "לאזנו", "יצא"]

def words : List String := paragraph28 ++ paragraph29
abbrev instruction (spoken heard : Bool) := spoken && heard
abbrev rabbisDischarge (spoken : Bool) := spoken

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["ולרבי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 8).take 6 = ["השמע", "לאזניך", "מה", "שאתה", "מוציא", "מפיך"]) ∧
    (instruction true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s h : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 19).take 4 = ["לא", "השמיע", "לאזנו", "יצא"]) ∧
    ((rabbisDischarge s = true ∧ instruction s h = false) ↔ s = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.HearingOnesOwnRecitation
