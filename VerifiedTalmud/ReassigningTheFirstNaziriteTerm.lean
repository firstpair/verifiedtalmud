import VerifiedTalmud.Catalog
/-! 28a:4–7. Record credited days for the two vows in order. With annulment the elapsed term is reassigned to the second vow. After the challenge to the shaving explanation attributed to Eliezer, model Rav Ashi’s explanation using the first vow as the obstacle. -/
namespace Talmud.ReassigningTheFirstNaziriteTerm
open Catalog

def paragraph4 : List String := ["מיתיבי", "מי", "שנדר", "שתי", "נזירות", "ומנה", "ראשונה", "והפריש", "עליה", "קרבן", "ואח\"כ", "נשאל", "על", "הראשונה", "עלתה", "לו", "שניה", "בראשונה"]
def paragraph5 : List String := ["הכא", "במאי", "עסקינן", "בשלא", "כיפר"]
def paragraph6 : List String := ["והתניא", "כיפר", "בשלא", "גלח", "ור\"א", "היא", "דאמר", "תגלחת", "מעכבא"]
def paragraph7 : List String := ["והתניא", "גלח", "אמר", "רב", "אשי", "נזירות", "קא", "רמית", "מי", "גרם", "לשניה", "שלא", "תחול", "ראשונה", "ואינה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev credited (annulled : Bool) (days : Nat) := if annulled then (0,days) else (days,0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 27).take 1 = ["ור\"א"]) else
  if p = «rav-ashi» then decide ((words.drop 35).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 1).take 6 = ["מי", "שנדר", "שתי", "נזירות", "ומנה", "ראשונה"] ∧
     (words.drop 11).take 7 = ["נשאל", "על", "הראשונה", "עלתה", "לו", "שניה", "בראשונה"]) ∧
    ((credited true n).1 + (credited true n).2 = (credited false n).1 + (credited false n).2) := by
  refine ⟨by decide, ?_⟩
  simp [credited]

theorem consequence (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 25).take 7 = ["בשלא", "גלח", "ור\"א", "היא", "דאמר", "תגלחת", "מעכבא"] ∧
     (words.drop 32).take 5 = ["והתניא", "גלח", "אמר", "רב", "אשי"] ∧
     (words.drop 40).take 7 = ["מי", "גרם", "לשניה", "שלא", "תחול", "ראשונה", "ואינה"]) ∧
    ((credited true n).2 = (credited false n).1 ∧ (credited true n).1 = 0) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl⟩

end Talmud.ReassigningTheFirstNaziriteTerm
