import VerifiedTalmud.Catalog
/-! 49a:5–6. Days are numbered from birth. They learn from the census in the wilderness, which counts from a month and upward. Rabbi Akiva is in doubt and leaves the money where it is. -/
namespace Talmud.ThirtiethDayOfTheFirstborn
open Catalog

def paragraph5 : List String := ["מתני׳", "מת", "הבן", "בתוך", "שלשים", "יום", "אע\"פ", "שנתן", "לכהן", "יחזיר", "לאחר", "ל'", "יום", "אע\"פ", "שלא", "נתן", "יתן", "מת", "ביום", "שלשים", "כיום", "שלפניו", "ר'", "עקיבא", "אומר", "אם", "נתן", "לא", "יטול", "ואם", "לא", "נתן", "לא", "יתן:"]
def paragraph6 : List String := ["גמ׳", "מאי", "טעמייהו", "דרבנן", "גמרי", "(במדבר", "יח", "טז)", "חדש", "(במדבר", "ג", "מ)", "חדש", "ממדבר", "מה", "התם", "ומעלה", "אף", "הכא", "נמי", "ומעלה"]

def words : List String := paragraph5 ++ paragraph6
def withinMonth (day : Nat) := day ≤ 30
def dueFrom (day : Nat) := 30 < day

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 23).take 4 = ["עקיבא", "אומר", "אם", "נתן"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 5 = ["מת", "ביום", "שלשים", "כיום", "שלפניו"]) ∧
    (d = 30 → withinMonth d) := by
  refine ⟨by decide, ?_⟩
  unfold withinMonth
  omega

theorem consequence (d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 48).take 7 = ["מה", "התם", "ומעלה", "אף", "הכא", "נמי", "ומעלה"]) ∧
    (withinMonth d → ¬ dueFrom d) := by
  refine ⟨by decide, ?_⟩
  unfold withinMonth dueFrom
  omega

end Talmud.ThirtiethDayOfTheFirstborn
