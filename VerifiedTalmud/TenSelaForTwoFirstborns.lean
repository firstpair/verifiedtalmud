import VerifiedTalmud.Catalog
/-! 48b:11–12. Two wives who had not given birth bore two males; the father pays five sela for each, ten in all. If one died within thirty days and the ten went to one priest, the priest returns five; if two priests received them, nothing can be recovered. The flags are counted as 1 for the death and for a single priest. A male and a female, or two males and a female, give five sela, since one male is certainly a firstborn or may be; two females and a male, or two of each, give nothing, since a female may have opened each womb. -/
namespace Talmud.TenSelaForTwoFirstborns
open Catalog

def paragraph11 : List String := ["מתני׳", "שתי", "נשים", "שלא", "בכרו", "וילדו", "שני", "זכרים", "נותן", "י'", "סלעים", "לכהן", "מת", "אחד", "מהן", "בתוך", "שלשים", "יום", "אם", "לכהן", "אחד", "נתן", "יחזיר", "לו", "חמש", "סלעים", "ואם", "לשני", "כהנים", "נתן", "אינו", "יכול", "להוציא", "מידם"]
def paragraph12 : List String := ["זכר", "ונקבה", "או", "שני", "זכרים", "ונקבה", "נותן", "חמש", "סלעים", "לכהן", "שתי", "נקבות", "וזכר", "או", "שני", "זכרים", "ושתי", "נקבות", "אין", "כאן", "לכהן", "כלום"]

def words : List String := paragraph11 ++ paragraph12
abbrev returned (paid oneDied onePriest : Nat) : Nat := if oneDied = 1 ∧ onePriest = 1 then paid / 2 else 0
abbrev owed (males females : Nat) : Nat := if females = 0 then 5 * males else if females = 1 ∧ 1 ≤ males ∧ males ≤ 2 then 5 else 0

theorem textualCase  :
    ((words.drop 22).take 4 = ["יחזיר", "לו", "חמש", "סלעים"]) ∧
    (returned 10 1 1 = 5 ∧ returned 10 1 0 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 12 = ["שתי", "נקבות", "וזכר", "או", "שני", "זכרים", "ושתי", "נקבות", "אין", "כאן", "לכהן", "כלום"]) ∧
    (owed 2 0 = 10 ∧ owed 1 1 = 5 ∧ owed 2 1 = 5 ∧ owed 1 2 = 0 ∧ owed 2 2 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TenSelaForTwoFirstborns
