import VerifiedTalmud.Catalog
/-! 51b:1. The first field names what is redeemed and the second the proposed means. The correction reverses the role of consecrated property relative to the initial question. The aligned explanation supplies the three excluded means of redemption from the previous list. -/
namespace Talmud.TheDirectionOfRedemption
open Catalog

def words : List String := ["ולא", "הקדשות", "בכל", "אלו:"]

abbrev excluded556 := ["slaves","documents","land"]
abbrev roles556 (revised : Bool) := if revised then ("consecrated","listed items") else ("firstborn","consecrated")

theorem textualCase  :
    ((words.drop 0).take 4 = ["ולא", "הקדשות", "בכל", "אלו:"]) ∧
    ((roles556 true).1 = (roles556 false).2 ∧ (roles556 true).2 = "listed items") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 4 = ["ולא", "הקדשות", "בכל", "אלו:"]) ∧
    (excluded556.length = 3 ∧ "land" ∈ excluded556 ∧ "documents" ∈ excluded556 ∧ "slaves" ∈ excluded556) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDirectionOfRedemption
