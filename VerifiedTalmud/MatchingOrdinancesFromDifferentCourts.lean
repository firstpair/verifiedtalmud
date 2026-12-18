import VerifiedTalmud.Catalog
/-! 131b:1–4. Elazar ben Azarya compares inheritance and maintenance. Model the timing restriction alone as an implication from support to the death of the father whenever the clauses align. The objection allows deliberate conformity by the later court. This defeats an inference from alignment to common authorship. -/
namespace Talmud.MatchingOrdinancesFromDifferentCourts
open Catalog

def paragraph1 : List String := ["ממאי", "דבחד", "בי", "דינא", "איתקון", "דלמא", "בתרי", "בי", "דינא", "איתקון"]
def paragraph2 : List String := ["לא", "סלקא", "דעתך", "דקתני", "רישא", "זה", "מדרש", "דרש", "ר'", "אלעזר", "בן", "עזריה", "לפני", "חכמים", "בכרם", "ביבנה", "הבנים", "יירשו", "והבנות", "יזונו", "מה", "הבנים", "אינן", "יורשין", "אלא", "לאחר", "מיתת", "אביהם", "אף", "בנות", "לא", "יזונו", "אלא", "לאחר", "מיתת", "אביהן"]
def paragraph3 : List String := ["אי", "אמרת", "בשלמא", "בחד", "בי", "דינא", "איתקון", "היינו", "דילפינן", "תקנה", "מתקנה", "אלא", "אי", "אמרת", "בתרי", "בי", "דינא", "איתקון", "היכי", "ילפינן", "תקנה", "מתקנה"]
def paragraph4 : List String := ["ממאי", "דלמא", "לעולם", "אימא", "לך", "בתרי", "בי", "דינא", "איתקון", "ובי", "דינא", "בתרא", "תקון", "כבי", "דינא", "קמא", "כי", "היכי", "דלא", "תקשה", "תקנתא", "אתקנתא:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev aligned1925 (same copied : Bool) := same || copied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 18).take 4 = ["ר'", "אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (s c b d : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 30).take 8 = ["מה", "הבנים", "אינן", "יורשין", "אלא", "לאחר", "מיתת", "אביהם"] ∧
     (words.drop 38).take 8 = ["אף", "בנות", "לא", "יזונו", "אלא", "לאחר", "מיתת", "אביהן"]) ∧
    (aligned1925 s c = true → ((b = true → d = true) ↔ (b && !d) = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> cases b <;> cases d <;> decide

theorem consequence (c x : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 73).take 11 = ["בתרי", "בי", "דינא", "איתקון", "ובי", "דינא", "בתרא", "תקון", "כבי", "דינא", "קמא"]) ∧
    (aligned1925 false c = aligned1925 true x ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases x <;> decide

end Talmud.MatchingOrdinancesFromDifferentCourts
