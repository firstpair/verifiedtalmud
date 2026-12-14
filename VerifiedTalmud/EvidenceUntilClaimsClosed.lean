import VerifiedTalmud.Catalog
/-! 31b:5. A true flag means his claims have been closed in the sense the report specifies. The closing point is the litigant’s own call for named witnesses. The model compares two moments by that test alone. -/
namespace Talmud.EvidenceUntilClaimsClosed
open Catalog

def words : List String := ["כי", "אתא", "רב", "דימי", "אמר", "ר'", "יוחנן", "לעולם", "מביא", "ראיה", "וסותר", "עד", "שיסתתם", "טענותיו", "ויאמר", "קרבו", "פלוני", "ופלוני", "והעידוני"]

abbrev mayOverturn (closed : Bool) := !closed

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 3).take 1 = ["דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 7 = ["לעולם", "מביא", "ראיה", "וסותר", "עד", "שיסתתם", "טענותיו"]) ∧
    (mayOverturn c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 5 = ["ויאמר", "קרבו", "פלוני", "ופלוני", "והעידוני"]) ∧
    (mayOverturn a = mayOverturn b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.EvidenceUntilClaimsClosed
