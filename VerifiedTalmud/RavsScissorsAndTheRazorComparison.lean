import VerifiedTalmud.Catalog
/-! 58b:10–11. Test the two specified areas as a single class. The flag tracks this particular objection only. Restrict the instruments to scissors and a razor. Closeness describes the effect of the scissors. -/
namespace Talmud.RavsScissorsAndTheRazorComparison
open Catalog

def paragraph10 : List String := ["אמר", "רב", "מיקל", "אדם", "כל", "גופו", "בתער", "מיתיבי", "המעביר", "בית", "השחי", "ובית", "הערוה", "הרי", "זה", "לוקה"]
def paragraph11 : List String := ["הא", "בתער", "הא", "במספרים", "והא", "רב", "נמי", "בתער", "קאמר", "כעין", "תער"]

def words : List String := paragraph10 ++ paragraph11
abbrev objection (specifiedArea realRazor : Bool) := specifiedArea && realRazor
abbrev likeRazor (realRazor close : Bool) := !realRazor && close

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["אמר", "רב", "מיקל", "אדם", "כל", "גופו", "בתער"] ∧
     (words.drop 8).take 8 = ["המעביר", "בית", "השחי", "ובית", "הערוה", "הרי", "זה", "לוקה"]) ∧
    (objection a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 16).take 4 = ["הא", "בתער", "הא", "במספרים"] ∧
     (words.drop 25).take 2 = ["כעין", "תער"]) ∧
    (likeRazor r true = true ↔ objection true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavsScissorsAndTheRazorComparison
