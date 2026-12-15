import VerifiedTalmud.Catalog
/-! 13a:9–11. Consider only the risk of two surviving wives when the condition of death is unmet. Compare only these three formulations of the restriction. -/
namespace Talmud.TwoHouseholdsAndLifetimeConditions
open Catalog

def paragraph9 : List String := ["אלא", "דאמר", "לה", "על", "מנת", "שתמות", "[אחת", "מכם]", "מיתה", "הא", "קיימא", "הך", "מיתה", "הך", "הא", "קיימא", "הא", "ודילמא", "לא", "מייתא", "ולא", "חדא", "מינייהו", "והוה", "ליה", "שני", "בתים"]
def paragraph10 : List String := ["ועוד", "כי", "האי", "גוונא", "מי", "הוי", "גיטא", "והאמר", "רבא", "הרי", "זה", "גיטיך", "על", "מנת", "שלא", "תשתי", "יין", "כל", "ימי", "חיי", "וחייכי", "אין", "זה", "כריתות"]
def paragraph11 : List String := ["כל", "ימי", "חיי", "פלוני", "הרי", "זה", "כריתות"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev twoHouses (firstDies secondDies : Bool) := !firstDies && !secondDies
inductive Life where | husband | wife | other deriving DecidableEq
open Life
abbrev severs (l : Life) := l == other

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 35).take 1 = ["רבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 3).take 5 = ["על", "מנת", "שתמות", "[אחת", "מכם]"] ∧
     (words.drop 17).take 10 = ["ודילמא", "לא", "מייתא", "ולא", "חדא", "מינייהו", "והוה", "ליה", "שני", "בתים"]) ∧
    (twoHouses a b = true ↔ (a || b) = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 34).take 17 = ["והאמר", "רבא", "הרי", "זה", "גיטיך", "על", "מנת", "שלא", "תשתי", "יין", "כל", "ימי", "חיי", "וחייכי", "אין", "זה", "כריתות"] ∧
     (words.drop 51).take 7 = ["כל", "ימי", "חיי", "פלוני", "הרי", "זה", "כריתות"]) ∧
    (severs husband = false ∧ severs wife = false ∧ severs other = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoHouseholdsAndLifetimeConditions
