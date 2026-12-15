import VerifiedTalmud.Catalog
/-! 18b:10–11. The flag marks a garment worn where others can see it. A night garment is excluded. A blind man’s garment is seen by others; a night garment is not. -/
namespace Talmud.BlindMansGarmentIncluded
open Catalog

def paragraph10 : List String := ["ואידך", "האי", "אשר", "תכסה", "בה", "מאי", "עביד", "ליה", "מיבעי", "ליה", "לכדתניא", "(במדבר", "טו,", "לט)", "וראיתם", "אותו", "פרט", "לכסות", "לילה", "או", "אינו", "אלא", "פרט", "לכסות", "סומא", "כשהוא", "אומר", "אשר", "תכסה", "בה", "הרי", "כסות", "סומא", "אמור", "הא", "מה", "אני", "מקיים", "וראיתם", "אותו", "פרט", "לכסות", "לילה"]
def paragraph11 : List String := ["ומה", "ראית", "לרבות", "כסות", "סומא", "ולהוציא", "כסות", "לילה", "מרבה", "אני", "כסות", "סומא", "שישנה", "בראיה", "אצל", "אחרים", "ומוציא", "אני", "כסות", "לילה", "שאינה", "בראיה", "אצל", "אחרים"]

def words : List String := paragraph10 ++ paragraph11
abbrev needsTzitzit (seenByOthers : Bool) : Bool := seenByOthers

theorem textualCase  :
    ((words.drop 16).take 3 = ["פרט", "לכסות", "לילה"]) ∧
    (needsTzitzit false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 51).take 8 = ["מרבה", "אני", "כסות", "סומא", "שישנה", "בראיה", "אצל", "אחרים"]) ∧
    (needsTzitzit true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlindMansGarmentIncluded
