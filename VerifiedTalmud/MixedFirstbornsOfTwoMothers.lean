import VerifiedTalmud.Catalog
/-! 48b:16–17. If the two wives bore a male and a female and the infants were mixed up, the fathers are exempt and the son must redeem himself. The flags mark a male and a female among the infants. When only one wife had not given birth before and both bore males who were mixed up, her husband gives five sela to the priest. The flag marks a first birth; the model returns the redemption owed. -/
namespace Talmud.MixedFirstbornsOfTwoMothers
open Catalog

def paragraph16 : List String := ["זכר", "ונקבה", "האבות", "פטורין", "והבן", "חייב", "לפדות", "את", "עצמו", "שתי", "נקבות", "וזכר", "או", "שתי", "נקבות", "ושני", "זכרים", "אין", "כאן", "לכהן", "כלום"]
def paragraph17 : List String := ["אחת", "בכרה", "ואחת", "שלא", "בכרה", "של", "שני", "אנשים", "וילדו", "שני", "זכרים", "זה", "שלא", "בכרה", "אשתו", "נותן", "חמש", "סלעים", "לכהן", "זכר", "ונקבה", "אין", "כאן", "לכהן", "כלום:"]

def words : List String := paragraph16 ++ paragraph17
abbrev sonRedeemsHimself (male female : Bool) : Bool := male && female
abbrev paid (firstBirth : Bool) (sela : Nat) : Nat := if firstBirth then sela else 0

theorem textualCase (f : Bool) :
    ((words.drop 0).take 9 = ["זכר", "ונקבה", "האבות", "פטורין", "והבן", "חייב", "לפדות", "את", "עצמו"]) ∧
    (sonRedeemsHimself true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    ((words.drop 32).take 8 = ["זה", "שלא", "בכרה", "אשתו", "נותן", "חמש", "סלעים", "לכהן"]) ∧
    (paid true 5 = 5 ∧ paid false 5 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MixedFirstbornsOfTwoMothers
