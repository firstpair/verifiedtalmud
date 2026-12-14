import VerifiedTalmud.Catalog
/-! 29b:12–13. Let b and d be the distinct times of the shofar blast and of the deliberation. Rabban Yoḥanan ben Zakkai puts the blast first and the sons of Beteira the deliberation. The flag records that the shofar has already been sounded in Yavneh. The reply treats the completed act as closing the debate. -/
namespace Talmud.BlowThenDeliberate
open Catalog

def paragraph12 : List String := ["משחרב", "בהמ\"ק", "התקין", "רבי", "יוחנן", "בן", "זכאי", "כו':", "תנו", "רבנן", "פעם", "אחת", "חל", "ראש", "השנה", "להיות", "בשבת", "[והיו", "כל", "הערים", "מתכנסין]", "אמר", "להם", "רבן", "יוחנן", "בן", "זכאי", "לבני", "בתירה", "נתקע", "אמרו", "לו", "נדון"]
def paragraph13 : List String := ["אמר", "להם", "נתקע", "ואחר", "כך", "נדון", "לאחר", "שתקעו", "אמרו", "לו", "נדון", "אמר", "להם", "כבר", "נשמעה", "קרן", "ביבנה", "ואין", "משיבין", "לאחר", "מעשה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev reopen (blown : Bool) := !blown

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 4).take 3 = ["יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (b d : Nat) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 21).take 9 = ["אמר", "להם", "רבן", "יוחנן", "בן", "זכאי", "לבני", "בתירה", "נתקע"]) ∧
    (b ≠ d → (b < d ↔ ¬ d < b)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 46).take 8 = ["כבר", "נשמעה", "קרן", "ביבנה", "ואין", "משיבין", "לאחר", "מעשה:"]) ∧
    (reopen b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BlowThenDeliberate
