import VerifiedTalmud.Catalog
/-! 11a:15. In the Others’ reading, the first phrase already supplies her status. The second can therefore address his status. Coordinates represent the two possible targets. The transfer is conditional on redundancy for her. Exactly one target receives the clause in this argument. -/
namespace Talmud.TheSurplusClauseAboutFreedom
open Catalog

def words : List String := ["לאחרים", "בשלמא", "והפדה", "לא", "נפדתה", "קסבר", "דברה", "תורה", "כלשון", "בני", "אדם", "אלא", "הא", "דעבד", "כנעני", "מנלן", "אמר", "קרא", "כי", "לא", "חופשה", "אם", "אינו", "ענין", "לדידה", "תנהו", "ענין", "לדידיה:"]

abbrev assign146 (known : Bool) := (!known,known)

theorem textualCase  :
    ((words.drop 2).take 3 = ["והפדה", "לא", "נפדתה"] ∧
     (words.drop 6).take 5 = ["דברה", "תורה", "כלשון", "בני", "אדם"] ∧
     (words.drop 18).take 3 = ["כי", "לא", "חופשה"]) ∧
    (assign146 true = (false,true) ∧ assign146 false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    ((words.drop 21).take 7 = ["אם", "אינו", "ענין", "לדידה", "תנהו", "ענין", "לדידיה:"]) ∧
    ((assign146 k).1 ≠ (assign146 k).2 ∧ ((assign146 k).2 = true ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.TheSurplusClauseAboutFreedom
