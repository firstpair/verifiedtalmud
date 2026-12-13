import VerifiedTalmud.Catalog
/-! 68b:19–20. The unprefixed term appears four times, twice in setting up the comparison and twice in applying it. None belongs to the preceding question about grains. The two five-word clauses have the same middle expression and end in the same grain. The fourth words mark the shift from Egypt to subsequent generations. -/
namespace Talmud.RabbahAndEliezerOnTheBarleyComparison
open Catalog

def paragraph19 : List String := ["אמר", "רבה", "תא", "שמע", "(ויקרא", "ב,", "יד)", "ואם", "תקריב", "מנחת", "ביכורים", "במנחת", "העומר", "הכתוב", "מדבר", "מהיכן", "באה", "מן", "השעורין", "אתה", "אומר", "מן", "השעורין", "או", "אינו", "אלא", "מן", "החיטין"]
def paragraph20 : List String := ["רבי", "אליעזר", "אומר", "נאמר", "אביב", "במצרים", "ונאמר", "אביב", "לדורות", "מה", "אביב", "האמור", "במצרים", "שעורין", "אף", "אביב", "האמור", "לדורות", "שעורין"]

def words : List String := paragraph19 ++ paragraph20
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 32).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 29).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 11).take 4 = ["במנחת", "העומר", "הכתוב", "מדבר"] ∧
     (words.drop 31).take 6 = ["נאמר", "אביב", "במצרים", "ונאמר", "אביב", "לדורות"]) ∧
    (hits.length = 4 ∧ paragraph19.length < hits.headD 0 ∧ hits[1]? = some (hits.headD 0 + 3)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 37).take 5 = ["מה", "אביב", "האמור", "במצרים", "שעורין"] ∧
     (words.drop 42).take 5 = ["אף", "אביב", "האמור", "לדורות", "שעורין"]) ∧
    (let x := (words.drop 37).take 5; let y := (words.drop 42).take 5; (x.drop 1).take 2 = (y.drop 1).take 2 ∧ x[3]? ≠ y[3]? ∧ x.getLast? = y.getLast?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbahAndEliezerOnTheBarleyComparison
