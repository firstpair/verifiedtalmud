import VerifiedTalmud.Catalog
/-! 4a:10–11. Count occurrences in the Ezra quotation without adding quantities expressed in unlike units. Compare two explanations of the same policy change, deterioration and newly acquired knowledge of requirements. -/
namespace Talmud.TheFourLimitsAndTheAlternativeExplanation
open Catalog

def paragraph10 : List String := ["איבעית", "אימא", "מנלן", "דאחמיץ", "מהכא", "(עזרא", "ז,", "כב)", "עד", "כסף", "ככרין", "מאה", "ועד", "חנטין", "כורין", "מאה", "ועד", "חמר", "בתין", "מאה", "ועד", "בתין", "משח", "מאה", "ומלח", "די", "לא", "כתב", "וגו'", "מעיקרא", "בלא", "קיצותא", "והשתא", "בקיצותא"]
def paragraph11 : List String := ["ודילמא", "מעיקרא", "לא", "הוה", "קים", "ליה", "בקיצותא", "אלא", "מחוורתא", "כדשניין", "מעיקרא:"]

def words : List String := paragraph10 ++ paragraph11
abbrev policy63 (corrupt informed : Bool) := corrupt || informed

def inPassage (p : Person) : Bool :=
  if p = «ezra» then decide ((words.drop 5).take 1 = ["(עזרא"]) else
  false

theorem textualCase  :
    (inPassage «ezra» = true ∧
     (words.drop 8).take 16 = ["עד", "כסף", "ככרין", "מאה", "ועד", "חנטין", "כורין", "מאה", "ועד", "חמר", "בתין", "מאה", "ועד", "בתין", "משח", "מאה"] ∧
     (words.drop 24).take 4 = ["ומלח", "די", "לא", "כתב"]) ∧
    (paragraph10.count "מאה" = 4 ∧ (paragraph10.take (paragraph10.idxOf "ומלח")).count "מאה" = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ezra» = true ∧
     (words.drop 29).take 5 = ["מעיקרא", "בלא", "קיצותא", "והשתא", "בקיצותא"] ∧
     (words.drop 34).take 7 = ["ודילמא", "מעיקרא", "לא", "הוה", "קים", "ליה", "בקיצותא"]) ∧
    (policy63 false false = false ∧ policy63 true false = true ∧ policy63 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFourLimitsAndTheAlternativeExplanation
