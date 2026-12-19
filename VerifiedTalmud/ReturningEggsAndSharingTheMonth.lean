import VerifiedTalmud.Catalog
/-! 102a:24–27. Model the alternatives in the eggs question. Distinguish ordinary acquisition after dispatch, the duty to send the mother, and the remaining appeal to peaceful relations. At the stated rate in half-dinars the annual and monthly clauses agree for twelve months. Rabban Shimon ben Gamliel and Rabbi Yosei split the extra month in the mixed contract, giving the exact midpoint. -/
namespace Talmud.ReturningEggsAndSharingTheMonth
open Catalog

def paragraph24 : List String := ["א\"ה", "אסורות", "בגזל", "מפני", "דרכי", "שלום", "אי", "דשלחה", "גזל", "מעליא", "הוא", "אי", "דלא", "שלחה", "הא", "בעי", "שלוחה"]
def paragraph25 : List String := ["בקטן", "דלאו", "בר", "שילוח", "הוא", "קטן", "בר", "דרכי", "שלום", "הוא", "ה\"ק", "אביו", "של", "קטן", "חייב", "להחזיר", "לו", "מפני", "דרכי", "שלום:"]
def paragraph26 : List String := ["מתני׳", "המשכיר", "בית", "לחבירו", "לשנה", "נתעברה", "השנה", "נתעברה", "לשוכר", "השכיר", "לו", "לחדשים", "נתעברה", "השנה", "נתעברה", "למשכיר"]
def paragraph27 : List String := ["מעשה", "בציפורי", "באחד", "ששכר", "מרחץ", "מחבירו", "בשנים", "עשר", "זהב", "לשנה", "מדינר", "זהב", "לחדש"]

def words : List String := paragraph24 ++ paragraph25 ++ paragraph26 ++ paragraph27
def context102bp1 : List String := ["ובא", "מעשה", "לפני", "רבן", "שמעון", "בן", "גמליאל", "ולפני", "ר'", "יוסי", "ואמרו", "יחלוקו", "את", "חדש", "העיבור:"]
inductive Reason where
  | returnByFather | sendMother | ordinaryTheft
  deriving DecidableEq
def issue (minor sent : Bool) : Reason :=
  if sent then .ordinaryTheft else if minor then .returnByFather else .sendMother
def rentInHalves (monthly : Bool) (months : Nat) := if monthly then 2*months else 24
def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context102bp1.drop 3).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context102bp1.drop 8).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (young sent : Bool) :
    ((words.drop 6).take 11 = ["אי", "דשלחה", "גזל", "מעליא", "הוא", "אי", "דלא", "שלחה", "הא", "בעי", "שלוחה"] ∧
     (words.drop 17).take 5 = ["בקטן", "דלאו", "בר", "שילוח", "הוא"] ∧
     (words.drop 28).take 9 = ["אביו", "של", "קטן", "חייב", "להחזיר", "לו", "מפני", "דרכי", "שלום:"]) ∧
    (issue young sent = .returnByFather ↔ young = true ∧ sent = false) := by
  refine ⟨by decide, ?_⟩
  cases young <;> cases sent <;> decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 41).take 5 = ["לשנה", "נתעברה", "השנה", "נתעברה", "לשוכר"] ∧
     (words.drop 48).take 5 = ["לחדשים", "נתעברה", "השנה", "נתעברה", "למשכיר"] ∧
     (words.drop 59).take 7 = ["בשנים", "עשר", "זהב", "לשנה", "מדינר", "זהב", "לחדש"]) ∧
    (((context102bp1.drop 11).take 4 = ["יחלוקו", "את", "חדש", "העיבור:"]) ∧ (rentInHalves true 12 = rentInHalves false 12 ∧ rentInHalves false 13 + 1 = 25 ∧ 25 + 1 = rentInHalves true 13)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReturningEggsAndSharingTheMonth
