import VerifiedTalmud.Catalog
/-! 21a:6. The first flag marks a vessel pure inside, the second a decree for fear that its impure back touches the teruma. Rav Huna son of Rav Yehoshua keeps the names unreversed and sets the case in a vessel pure inside and impure outside. The flags are as above. One might have decreed against such a vessel lest its back touch the teruma; the mishna teaches that no such decree applies. -/
namespace Talmud.VesselPureInsideImpureOutside
open Catalog

def words : List String := ["רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "לעולם", "לא", "תיפוך", "הכא", "במאי", "עסקינן", "בכלי", "שתוכו", "טהור", "וגבו", "טמא", "מהו", "דתימא", "ניגזור", "דילמא", "נגע", "גבו", "בתרומה", "קמ\"ל:"]

abbrev permitted (interiorPure decreeFear : Bool) : Bool := interiorPure && !decreeFear

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 0).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 12).take 5 = ["בכלי", "שתוכו", "טהור", "וגבו", "טמא"]) ∧
    (permitted true false = true ∧ permitted false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 17).take 7 = ["מהו", "דתימא", "ניגזור", "דילמא", "נגע", "גבו", "בתרומה"]) ∧
    (permitted true true = false ∧ permitted true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.VesselPureInsideImpureOutside
