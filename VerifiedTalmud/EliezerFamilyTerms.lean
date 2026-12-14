import VerifiedTalmud.Catalog
/-! 51a:2–3. Count the repeated two-word subject and predicate without treating either exclusion as another positive clause. Compare the last repeated clause with the attribution and the two kinship terms. -/
namespace Talmud.EliezerFamilyTerms
open Catalog

def paragraph2 : List String := ["(ויקרא", "כא,", "ט)", "היא", "בשריפה", "ואין", "בועלה", "בשריפה", "היא", "בשריפה", "ואין", "זוממיה", "בשריפה"]
def paragraph3 : List String := ["רבי", "אליעזר", "אומר", "את", "אביה", "בשריפה", "ואת", "חמיה", "בסקילה"]

def words : List String := paragraph2 ++ paragraph3
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 3).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 14).take 1 = ["אליעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 3).take 5 = ["היא", "בשריפה", "ואין", "בועלה", "בשריפה"] ∧
     (words.drop 8).take 5 = ["היא", "בשריפה", "ואין", "זוממיה", "בשריפה"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 9 = ["רבי", "אליעזר", "אומר", "את", "אביה", "בשריפה", "ואת", "חמיה", "בסקילה"]) ∧
    (hits.reverse.headD 0 < 14 ∧ 14 < 17 ∧ 17 < 20) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezerFamilyTerms
