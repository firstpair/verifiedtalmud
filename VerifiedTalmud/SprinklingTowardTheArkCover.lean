import VerifiedTalmud.Catalog
/-! 55a:1. The flags mark that he sprinkles upward and that the sprinkling is toward the Ark cover. He then tilts his hand downward; the rule applies only when both hold. The flags mark that the sprinkling concerns the cover and that it is aimed at the cover’s thickness, not its top. Both make the rule of the baraita. -/
namespace Talmud.SprinklingTowardTheArkCover
open Catalog

def words : List String := ["כמנגדנא", "תנא", "כשהוא", "מזה", "אינו", "מזה", "על", "הכפורת", "אלא", "כנגד", "עוביה", "של", "כפורת", "כשהוא", "מזה", "למעלה", "מצדד", "ידו", "למטה", "וכשהוא", "מזה", "למטה", "מצדד", "ידו", "למעלה"]

abbrev tiltsDown (sprinklesUp onCover : Bool) : Bool := sprinklesUp && onCover
abbrev facesThickness (onCover againstEdge : Bool) : Bool := onCover && againstEdge

theorem textualCase (u c : Bool) :
    ((words.drop 13).take 6 = ["כשהוא", "מזה", "למעלה", "מצדד", "ידו", "למטה"]) ∧
    (tiltsDown u c = true ↔ u = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases c <;> decide

theorem consequence (c e : Bool) :
    ((words.drop 8).take 5 = ["אלא", "כנגד", "עוביה", "של", "כפורת"]) ∧
    (facesThickness c e = true ↔ c = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.SprinklingTowardTheArkCover
