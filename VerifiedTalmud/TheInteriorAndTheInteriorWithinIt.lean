import VerifiedTalmud.Catalog
/-! 3b:18–19. With no intervening vessel, this route of impurity applies to earthenware. Contact is a separate route. Food in the inner vessel lies beyond the outer vessel’s direct airspace rule. Even a rinsable inner vessel supplies the stated protection. -/
namespace Talmud.TheInteriorAndTheInteriorWithinIt
open Catalog

def paragraph18 : List String := ["חד", "לגופיה", "וחד", "לגזירה", "שוה"]
def paragraph19 : List String := ["חד", "תוכו", "של", "זה", "ולא", "תוכו", "של", "אחר", "אידך", "תוכו", "ולא", "תוך", "תוכו", "ואפילו", "כלי", "שטף", "מציל:"]

def words : List String := paragraph18 ++ paragraph19
abbrev air125 (earthen nested : Bool) := earthen && !nested

theorem textualCase (e : Bool) :
    ((words.drop 0).take 5 = ["חד", "לגופיה", "וחד", "לגזירה", "שוה"] ∧
     (words.drop 5).take 8 = ["חד", "תוכו", "של", "זה", "ולא", "תוכו", "של", "אחר"]) ∧
    (air125 e false = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 13).take 9 = ["אידך", "תוכו", "ולא", "תוך", "תוכו", "ואפילו", "כלי", "שטף", "מציל:"]) ∧
    (air125 e true = false ∧ (air125 e false ≠ air125 e true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TheInteriorAndTheInteriorWithinIt
