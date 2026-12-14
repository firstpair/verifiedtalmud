import VerifiedTalmud.Catalog
/-! 8a:4–6. The number is the claimants. They share a single portion, as only one of them is a priest. The first flag says the owner may himself be a priest, the second that the animal is blemished. Ours are given to the priest when blemished, but each of these can push off any priest by claiming priesthood. -/
namespace Talmud.PriestessAndMaidservantOffspring
open Catalog

def paragraph4 : List String := ["מתיב", "רב", "משרשיא", "כהנת", "שנתערבה", "ולדה", "בולד", "שפחתה", "הגדילו", "התערובות", "משחררין", "זה", "את", "זה", "ושניהם", "אוכלין", "בתרומה", "וחולקין", "חלק", "אחד", "על", "הגורן", "בכורן", "ירעו", "עד", "שיסתאבו", "ויאכלו", "במומן"]
def paragraph5 : List String := ["במאי", "עסקינן", "אילימא", "בזמן", "הזה", "מאי", "שנא", "דידן", "ומאי", "שנא", "דידהו", "דידן", "נמי", "מומין", "בעינן", "אלא", "לאו", "בזמן", "שבית", "המקדש", "קיים", "אי", "אמרת", "בשלמא", "אית", "להו", "לכהן", "זכייה", "בגוויה", "שפיר", "אלא", "אי", "אמרת", "לית", "ליה", "ליתי", "גזבר", "ולישקלא"]
def paragraph6 : List String := ["לעולם", "בזמן", "הזה", "ודקא", "קשיא", "לך", "מאי", "שנא", "דידן", "ומאי", "שנא", "דידהו", "אנן", "יהבינן", "ליה", "לכהן", "במומייהו", "אינהו", "כיון", "דאיכא", "בהו", "מקצת", "כהן", "מפקע", "ליה", "לכהנים"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev portions (claimants : Nat) : Nat := min claimants 1
abbrev givenToPriest (claimantMayBePriest blemished : Bool) := !claimantMayBePriest && blemished

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 0).take 3 = ["מתיב", "רב", "משרשיא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 17).take 5 = ["וחולקין", "חלק", "אחד", "על", "הגורן"]) ∧
    (n = 2 → portions n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold portions
  omega

theorem consequence (b : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     (words.drop 84).take 8 = ["כיון", "דאיכא", "בהו", "מקצת", "כהן", "מפקע", "ליה", "לכהנים"]) ∧
    (givenToPriest true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PriestessAndMaidservantOffspring
