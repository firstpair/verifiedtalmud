import VerifiedTalmud.Catalog
/-! 112a:4–5. The number counts baraitot: one imposes a sin offering, one exempts but forbids, one permits outright. Rulings are numbered 2 for a sin offering, 1 for exempt but forbidden, 0 for permitted. The first flag says the knot is a shoemaker’s; the second that the shoe is of the Maḥoza style. -/
namespace Talmud.ThreeBaraitotOnShoeStraps
open Catalog

def paragraph4 : List String := ["ורצועות", "מנעל", "וסנדל:", "איתמר", "התיר", "רצועות", "מנעל", "וסנדל", "תני", "חדא", "חייב", "חטאת", "ותניא", "אידך", "פטור", "אבל", "אסור", "ותניא", "אידך", "מותר", "לכתחילה", "קשיא", "מנעל", "אמנעל", "קשיא", "סנדל", "אסנדל"]
def paragraph5 : List String := ["מנעל", "אמנעל", "לא", "קשיא", "הא", "דקתני", "חייב", "חטאת", "בדאושכפי", "פטור", "אבל", "אסור", "בדרבנן", "מותר", "לכתחלה", "בדבני", "מחוזא"]

def words : List String := paragraph4 ++ paragraph5
abbrev strapRuling (shoemakersKnot mechozaShoe : Bool) : Nat := if shoemakersKnot then 2 else if mechozaShoe then 0 else 1
abbrev baraitot : Nat := 3

theorem textualCase (k : Nat) :
    ((words.drop 8).take 13 = ["תני", "חדא", "חייב", "חטאת", "ותניא", "אידך", "פטור", "אבל", "אסור", "ותניא", "אידך", "מותר", "לכתחילה"]) ∧
    (k < baraitot ↔ k = 0 ∨ k = 1 ∨ k = 2) := by
  refine ⟨by decide, ?_⟩
  unfold baraitot
  omega

theorem consequence (m : Bool) :
    ((words.drop 33).take 11 = ["חייב", "חטאת", "בדאושכפי", "פטור", "אבל", "אסור", "בדרבנן", "מותר", "לכתחלה", "בדבני", "מחוזא"]) ∧
    (strapRuling true m = 2 ∧ strapRuling false true = 0 ∧ strapRuling false false = 1) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ThreeBaraitotOnShoeStraps
