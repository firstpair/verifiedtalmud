import VerifiedTalmud.Catalog
/-! 56a:1–2. Answer 0 is the Gemara’s first resolution, answer 1 its alternative by season (the flag summer marks the season the praising baraita speaks of). Under the first answer the praising baraita means the roots, the deprecating one the leaves. The alternative answer distinguishes summer from winter rather than leaves from roots, so the part eaten no longer decides. -/
namespace Talmud.RadishLeavesAndRadishRoots
open Catalog

def paragraph1 : List String := ["פת", "קיבר", "ושכר", "חדש", "וירק", "לא", "קשיא", "הא", "בתומי", "וכרתי", "הא", "בשאר", "ירקי", "כדתניא", "שום", "ירק", "כרישין", "חצי", "ירק", "נראה", "צנון", "נראה", "סם", "חיים"]
def paragraph2 : List String := ["והא", "תניא", "נראה", "צנון", "נראה", "סם", "המות", "לא", "קשיא", "כאן", "בעלין", "כאן", "באמהות", "כאן", "בימות", "החמה", "כאן", "בימות", "הגשמים"]

def words : List String := paragraph1 ++ paragraph2
abbrev drugOfLife (answer : Nat) (root summer : Bool) : Bool := if answer == 0 then root else summer

theorem textualCase (s : Bool) :
    ((words.drop 20).take 4 = ["צנון", "נראה", "סם", "חיים"]) ∧
    (drugOfLife 0 true s = true ∧ drugOfLife 0 false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    ((words.drop 33).take 4 = ["כאן", "בעלין", "כאן", "באמהות"]) ∧
    (drugOfLife 1 r true = true ∧ drugOfLife 1 r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RadishLeavesAndRadishRoots
