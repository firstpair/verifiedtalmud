import VerifiedTalmud.Catalog
/-! 47a:14. Ruth is the cited book. Classify the two terms under the exposition of redemption as sale. Substitution denotes exchange. Exclusivity concerns these two glosses alone. -/
namespace Talmud.ShoeAndTheTwoTermsInRuth
open Catalog

def words : List String := ["כתנאי", "(רות", "ד,", "ז)", "וזאת", "לפנים", "בישראל", "על", "הגאולה", "ועל", "התמורה", "לקיים", "כל", "דבר", "שלף", "איש", "נעלו", "ונתן", "לרעהו", "גאולה", "זו", "מכירה", "וכן", "הוא", "אומר", "(ויקרא", "כז,", "כ)", "לא", "יגאל", "תמורה", "זו", "חליפין", "וכן", "הוא", "אומר", "(ויקרא", "כז,", "י)", "לא", "יחליפנו", "ולא", "ימיר", "אותו"]

inductive Term where | redemption | substitution deriving DecidableEq
open Term
abbrev sale (t : Term) := t = redemption
abbrev exchange (t : Term) := t = substitution

def inPassage (p : Person) : Bool :=
  if p = «ruth» then decide ((words.drop 1).take 1 = ["(רות"]) else
  false

theorem textualCase  :
    (inPassage «ruth» = true ∧
     (words.drop 1).take 3 = ["(רות", "ד,", "ז)"] ∧
     (words.drop 14).take 5 = ["שלף", "איש", "נעלו", "ונתן", "לרעהו"] ∧
     (words.drop 19).take 3 = ["גאולה", "זו", "מכירה"]) ∧
    (sale redemption ∧ ¬ sale substitution) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Term) :
    (inPassage «ruth» = true ∧
     (words.drop 30).take 3 = ["תמורה", "זו", "חליפין"] ∧
     (words.drop 39).take 5 = ["לא", "יחליפנו", "ולא", "ימיר", "אותו"]) ∧
    (exchange t ↔ ¬ sale t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ShoeAndTheTwoTermsInRuth
