import VerifiedTalmud.Catalog
/-! 68b:5–6. Compare subject matter only. With no new dispute, repeating the same method contributes no new distinction. In the Paschal offering case Rabbi Eliezer permits what Rabbi Yehoshua disputes. The disagreement supplies new content on the same method. -/
namespace Talmud.TheRepeatedInstrumentClause
open Catalog

def paragraph5 : List String := ["ולמאן", "דאמר", "אידי", "ואידי", "ביד", "ולא", "קשיא", "הא", "בלחה", "הא", "ביבשה", "מאי", "טעמא", "לא", "אמר", "אידי", "ואידי", "בלחה", "ולא", "קשיא", "הא", "ביד", "הא", "בכלי", "אמר", "לך", "כלי", "הא", "קתני", "התם", "אם", "בכלי", "כאן", "וכאן", "אסור"]
def paragraph6 : List String := ["ואידך", "הא", "דקתני", "כלי", "הכא", "פלוגתא", "דרבי", "אליעזר", "ור'", "יהושע", "אתא", "לאשמועינן:"]

def words : List String := paragraph5 ++ paragraph6
abbrev novel1327 (sameMethod disagreement : Bool) := !sameMethod || disagreement

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 41).take 2 = ["דרבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 43).take 2 = ["ור'", "יהושע"]) else
  false

theorem textualCase (same : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 30).take 5 = ["אם", "בכלי", "כאן", "וכאן", "אסור"]) ∧
    (novel1327 same false = false ↔ same = true) := by
  refine ⟨by decide, ?_⟩
  cases same <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 40).take 7 = ["פלוגתא", "דרבי", "אליעזר", "ור'", "יהושע", "אתא", "לאשמועינן:"]) ∧
    (novel1327 true true = true ∧ novel1327 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRepeatedInstrumentClause
