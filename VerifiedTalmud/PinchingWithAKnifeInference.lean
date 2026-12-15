import VerifiedTalmud.Catalog
/-! 65a:8. The flags mark a rite reserved for a priest and the rite of slaughter. Slaughter, though not reserved for a priest, requires a vessel (a knife). Pinching is reserved for a priest, so by the a fortiori argument it should require a vessel; the baraita states this as a possibility it goes on to reject. -/
namespace Talmud.PinchingWithAKnifeInference
open Catalog

def words : List String := ["יכול", "ימלקנו", "בסכין", "ודין", "הוא", "ומה", "אם", "שחיטה", "שלא", "קבע", "לה", "כהן", "קבע", "לה", "כלי", "מליקה", "שקבע", "לה", "כהן", "אינו", "דין", "שיקבע", "לה", "כלי"]

abbrev fixesVessel (fixesPriest isSlaughter : Bool) : Bool := isSlaughter || fixesPriest

theorem textualCase  :
    ((words.drop 5).take 10 = ["ומה", "אם", "שחיטה", "שלא", "קבע", "לה", "כהן", "קבע", "לה", "כלי"]) ∧
    (fixesVessel false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 9 = ["מליקה", "שקבע", "לה", "כהן", "אינו", "דין", "שיקבע", "לה", "כלי"]) ∧
    (fixesVessel true false = true ∧ fixesVessel false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PinchingWithAKnifeInference
