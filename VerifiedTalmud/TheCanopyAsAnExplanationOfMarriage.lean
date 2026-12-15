import VerifiedTalmud.Catalog
/-! 58a:4–6. Take marriage in the first clause to require consummation and the second to specify canopy alone. On this proposal entry under the canopy specifies what marriage means here. Track the subject of the reported entitlement before the ensuing discussion. -/
namespace Talmud.TheCanopyAsAnExplanationOfMarriage
open Catalog

def paragraph4 : List String := ["אלא", "אי", "איכא", "למימר", "בפלוגתא", "דהני", "תנאי", "דתניא", "נישאו", "זו", "וזו", "כשרות", "ופסולות", "או", "שנכנסו", "לחופה", "ולא", "נבעלו", "אוכלות", "משלו", "ואוכלות", "בתרומה"]
def paragraph5 : List String := ["נכנסו", "מכלל", "דנישאו", "נישאו", "ממש"]
def paragraph6 : List String := ["אלא", "לאו", "כגון", "שנכנסו", "לחופה", "ולא", "נבעלו", "וקתני", "אוכלות", "משלו", "ואוכלות", "בתרומה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev firstClause (explanatory canopy consummated : Bool) := canopy && (explanatory || consummated)
abbrev secondClause (canopy consummated : Bool) := canopy && !consummated

theorem textualCase (c a : Bool) :
    ((words.drop 8).take 3 = ["נישאו", "זו", "וזו"] ∧
     (words.drop 13).take 5 = ["או", "שנכנסו", "לחופה", "ולא", "נבעלו"] ∧
     (words.drop 22).take 5 = ["נכנסו", "מכלל", "דנישאו", "נישאו", "ממש"]) ∧
    ((firstClause false c a && secondClause c a) = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem consequence (c a : Bool) :
    ((words.drop 27).take 7 = ["אלא", "לאו", "כגון", "שנכנסו", "לחופה", "ולא", "נבעלו"] ∧
     (words.drop 34).take 5 = ["וקתני", "אוכלות", "משלו", "ואוכלות", "בתרומה"]) ∧
    ((firstClause true c a && secondClause c a) = true ↔ c = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.TheCanopyAsAnExplanationOfMarriage
