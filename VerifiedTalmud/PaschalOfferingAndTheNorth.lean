import VerifiedTalmud.Catalog
/-! 56a:11–12. A burnt offering has no fixed time for slaughter yet must be slaughtered in the north; the Paschal offering has a fixed time, so it should need the north as well. The flags mark a fixed time and a refutation. The burnt offering is notable in that it is burned whole, so nothing follows for the Paschal offering. -/
namespace Talmud.PaschalOfferingAndTheNorth
open Catalog

def paragraph11 : List String := ["דתניא", "רבי", "אליעזר", "בן", "יעקב", "אומר", "יכול", "יהא", "הפסח", "טעון", "צפון", "ודין", "הוא", "ומה", "עולה", "שלא", "קבע", "לה", "זמן", "בשחיטתה", "קבע", "לה", "צפון", "פסח", "שקבע", "לו", "זמן", "לשחיטתו", "אינו", "דין", "שקבע", "לו", "צפון"]
def paragraph12 : List String := ["מה", "לעולה", "שכן", "כליל"]

def words : List String := paragraph11 ++ paragraph12
abbrev inferenceHolds (fixedTime refuted : Bool) : Bool := fixedTime && !refuted

theorem textualCase  :
    ((words.drop 23).take 10 = ["פסח", "שקבע", "לו", "זמן", "לשחיטתו", "אינו", "דין", "שקבע", "לו", "צפון"]) ∧
    (inferenceHolds true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 33).take 4 = ["מה", "לעולה", "שכן", "כליל"]) ∧
    (inferenceHolds p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PaschalOfferingAndTheNorth
