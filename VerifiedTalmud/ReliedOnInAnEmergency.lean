import VerifiedTalmud.Catalog
/-! 9b:10–11. The first flag marks exigent circumstances, the second that many oppose Rabbi Eliezer. Before he recalled the majority, Rebbi ruled like Rabbi Eliezer. Rabbi Eliezer may be relied upon only in exigent circumstances. -/
namespace Talmud.ReliedOnInAnEmergency
open Catalog

def paragraph10 : List String := ["ת\"ר", "מעשה", "ועשה", "רבי", "כר'", "אליעזר", "לאחר", "שנזכר", "אמר", "כדי", "הוא", "ר'", "אליעזר", "לסמוך", "עליו", "בשעת", "הדחק", "מאי", "לאחר", "שנזכר", "אילימא", "לאחר", "שנזכר", "דאין", "הלכה", "כר'", "אליעזר", "אלא", "כרבנן", "בשעת", "הדחק", "היכי", "עביד", "כוותיה"]
def paragraph11 : List String := ["אלא", "דלא", "איתמר", "הילכתא", "לא", "כמר", "ולא", "כמר", "ומאי", "לאחר", "שנזכר", "לאחר", "שנזכר", "דלאו", "יחיד", "פליג", "עליה", "אלא", "רבים", "פליגי", "עליה", "אמר", "כדי", "הוא", "ר'", "אליעזר", "לסמוך", "עליו", "בשעת", "הדחק"]

def words : List String := paragraph10 ++ paragraph11
abbrev relies (exigent majorityAgainst : Bool) : Bool := exigent || !majorityAgainst

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 3 = ["ועשה", "רבי", "כר'"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 4).take 3 = ["כר'", "אליעזר", "לאחר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 5 = ["מעשה", "ועשה", "רבי", "כר'", "אליעזר"]) ∧
    (relies e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 8 = ["כדי", "הוא", "ר'", "אליעזר", "לסמוך", "עליו", "בשעת", "הדחק"]) ∧
    (relies true m = true ∧ relies false true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ReliedOnInAnEmergency
