import VerifiedTalmud.Catalog
/-! 7a:5–6. The communal bull lacks a fixed date and the ram is private. Turn off the separate edible-remainder reason to isolate each ground. For fixed communal service vary the presence of associated edible remainders. Model the three reasons in Rav Nahman’s response only. -/
namespace Talmud.ThreeReasonsForSeekingPureService
open Catalog

def paragraph5 : List String := ["מאי", "לאו", "פרים", "אילים", "וכבשים", "דחג"]
def paragraph6 : List String := ["אמר", "לך", "רב", "נחמן", "לא", "פרים", "פר", "ע\"ז", "אף", "על", "גב", "דציבור", "הוא", "כיון", "דלא", "קביע", "ליה", "זמן", "מהדרינן", "אילים", "באילו", "של", "אהרן", "דאע\"ג", "דקביע", "ליה", "זמן", "כיון", "דיחיד", "הוא", "מהדרינן", "כבשים", "בכבש", "הבא", "עם", "העומר", "דאיכא", "שיריים", "לאכילה"]

def words : List String := paragraph5 ++ paragraph6
abbrev seekPure (communal fixed edible : Bool) := !communal || !fixed || edible

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 2 = ["רב", "נחמן"]) else
  if p = «aaron» then decide ((words.drop 28).take 1 = ["אהרן"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 6).take 8 = ["אמר", "לך", "רב", "נחמן", "לא", "פרים", "פר", "ע\"ז"] ∧
     (words.drop 19).take 6 = ["כיון", "דלא", "קביע", "ליה", "זמן", "מהדרינן"] ∧
     (words.drop 25).take 4 = ["אילים", "באילו", "של", "אהרן"]) ∧
    (seekPure true false false = true ∧ seekPure false true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 37).take 8 = ["כבשים", "בכבש", "הבא", "עם", "העומר", "דאיכא", "שיריים", "לאכילה"]) ∧
    (seekPure true true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThreeReasonsForSeekingPureService
