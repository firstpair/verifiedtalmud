import VerifiedTalmud.Catalog
/-! 103a:10–11. Eruvin 103a:8 names Elazar and Yose ben Hanina without assigning the views. Model the Temple case. The first account allows the dry case even with an instrument. The second excludes an instrument throughout. For the hand case the first account allows even the moist case and the second requires dryness. Compare the two readings only. -/
namespace Talmud.TwoAccountsOfTheDryCase
open Catalog

def paragraph10 : List String := ["ולמאן", "דאמר", "הא", "ביד", "הא", "בכלי", "מאי", "טעמא", "לא", "אמר", "הא", "בלחה", "הא", "ביבישה", "אמר", "לך", "יבישה", "אפילו", "בכלי", "נמי", "שרי", "מ\"ט", "איפרוכי", "איפרכא"]
def paragraph11 : List String := ["ולמ\"ד", "הא", "בלחה", "והא", "ביבישה", "מאי", "טעמא", "לא", "אמר", "הא", "ביד", "הא", "בכלי", "אמר", "לך", "בכלי", "הא", "תנן", "אם", "בכלי", "כאן", "וכאן", "אסור"]

def words : List String := paragraph10 ++ paragraph11
def context103ap8 : List String := ["רבי", "אלעזר", "ורבי", "יוסי)", "(בן)", "חנינא", "חד", "אמר", "הא", "והא", "בלחה", "ולא", "קשיא", "כאן", "ביד", "כאן", "בכלי"]
abbrev first1934 (dry tool : Bool) := dry || !tool
abbrev second1934 (dry tool : Bool) := dry && !tool
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context103ap8.drop 0).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-yose-b-chanina» then decide ((context103ap8.drop 2).take 4 = ["ורבי", "יוסי)", "(בן)", "חנינא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 16).take 5 = ["יבישה", "אפילו", "בכלי", "נמי", "שרי"] ∧
     (words.drop 42).take 5 = ["אם", "בכלי", "כאן", "וכאן", "אסור"]) ∧
    (first1934 d true ≠ second1934 d true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 2).take 4 = ["הא", "ביד", "הא", "בכלי"] ∧
     (words.drop 10).take 4 = ["הא", "בלחה", "הא", "ביבישה"]) ∧
    (first1934 d t = second1934 d t ↔ d ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases t <;> decide

end Talmud.TwoAccountsOfTheDryCase
