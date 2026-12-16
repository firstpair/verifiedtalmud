import VerifiedTalmud.Catalog
/-! 99a:3–4. Exactly one of the two is his sister. Count only the rite with the other widow for discharge of the possible obligation. For each man the daughter could be either widow. Coverage under both assignments requires both rites. -/
namespace Talmud.TwoWidowsOfUncertainKinship
open Catalog

def paragraph3 : List String := ["לאחותו", "מספק", "כיצד", "אמו", "ואשה", "אחרת", "שילדו", "שתי", "נקבות", "במחבא", "ובאו", "אחיהן", "שלא", "מאותה", "האם", "ונשאום", "ומתו", "בלא", "בנים", "חולץ", "לשתיהן", "נמצא", "חולץ", "לאחותו", "מספק"]
def paragraph4 : List String := ["לבתו", "מספק", "כיצד", "אשתו", "ואשה", "אחרת", "שילדו", "שתי", "נקבות", "במחבא", "ובאו", "אחיהן", "ונשאום", "ומתו", "בלא", "בנים", "זה", "חולץ", "לבתו", "מספק", "וזה", "חולץ", "לבתו", "מספק"]

def words : List String := paragraph3 ++ paragraph4
abbrev covers132 (firstKin firstRite secondRite : Bool) := if firstKin then secondRite else firstRite

theorem textualCase (k : Bool) :
    ((words.drop 0).take 3 = ["לאחותו", "מספק", "כיצד"] ∧
     (words.drop 19).take 2 = ["חולץ", "לשתיהן"]) ∧
    (covers132 k true true = true ∧ covers132 k k (!k) = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 25).take 3 = ["לבתו", "מספק", "כיצד"] ∧
     (words.drop 41).take 8 = ["זה", "חולץ", "לבתו", "מספק", "וזה", "חולץ", "לבתו", "מספק"]) ∧
    ((covers132 true a b && covers132 false a b) = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TwoWidowsOfUncertainKinship
