import VerifiedTalmud.Catalog
/-! 134b:1–3. Track only the presumption of exemption in the two cases, assuming no other qualifying descendants. The added case includes a known brother. Compare the outcome before and after the son is credited. -/
namespace Talmud.AcknowledgmentDespiteAKnownBrother
open Catalog

def paragraph1 : List String := ["ליורשו", "פשיטא", "לפטור", "את", "אשתו", "מן", "היבום", "אצטריכא", "ליה"]
def paragraph2 : List String := ["הא", "נמי", "תנינא", "מי", "שאמר", "בשעת", "מיתתו", "יש", "לי", "בנים", "נאמן", "יש", "לי", "אחים", "אינו", "נאמן"]
def paragraph3 : List String := ["התם", "דלא", "מוחזק", "לן", "באח", "הכא", "אף", "על", "גב", "דמוחזק", "ליה", "באח"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev exempt (knownBrother acceptedSon : Bool) := !knownBrother || acceptedSon

theorem textualCase (s : Bool) :
    ((words.drop 2).take 5 = ["לפטור", "את", "אשתו", "מן", "היבום"] ∧
     (words.drop 16).take 4 = ["יש", "לי", "בנים", "נאמן"] ∧
     (words.drop 25).take 5 = ["התם", "דלא", "מוחזק", "לן", "באח"]) ∧
    (exempt false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    ((words.drop 30).take 7 = ["הכא", "אף", "על", "גב", "דמוחזק", "ליה", "באח"]) ∧
    (exempt b true ≠ exempt b false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AcknowledgmentDespiteAKnownBrother
