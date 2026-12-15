import VerifiedTalmud.Catalog
/-! 12a:2–3. Use abstract ordered slots. Even with the additional evening expression, any daily slot can be followed by the next slot under this constraint alone. Both offerings share one expression. Apply the baraita’s precedence rule to the additional wording for the Paschal offering. -/
namespace Talmud.TwoEveningExpressionsAndPrecedence
open Catalog

def paragraph2 : List String := ["התם", "נמי", "כתיב", "(דברים", "טז,", "ו)", "שם", "תזבח", "את", "הפסח", "בערב"]
def paragraph3 : List String := ["ההוא", "ליאוחר", "דבר", "הוא", "דאתא", "דתניא", "יאוחר", "דבר", "שנאמר", "בו", "בערב", "ובין", "הערבים", "לדבר", "שלא", "נאמר", "בו", "אלא", "בין", "הערבים", "בלבד"]

def words : List String := paragraph2 ++ paragraph3
abbrev order (extra : Bool) (daily paschal : Nat) := extra = true → daily < paschal

theorem textualCase (n : Nat) :
    ((words.drop 6).take 5 = ["שם", "תזבח", "את", "הפסח", "בערב"]) ∧
    (order true n (n+1)) := by
  refine ⟨by decide, ?_⟩
  simp [order]

theorem consequence (d p : Nat) :
    ((words.drop 17).take 15 = ["יאוחר", "דבר", "שנאמר", "בו", "בערב", "ובין", "הערבים", "לדבר", "שלא", "נאמר", "בו", "אלא", "בין", "הערבים", "בלבד"]) ∧
    (order true d p → ¬ p ≤ d) := by
  refine ⟨by decide, ?_⟩
  simp [order]

end Talmud.TwoEveningExpressionsAndPrecedence
