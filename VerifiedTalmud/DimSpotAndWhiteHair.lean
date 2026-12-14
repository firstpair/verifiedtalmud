import VerifiedTalmud.Catalog
/-! 75b:5. The first flag marks that the order is known, the second that the bright spot came before the white hair, the third the view of Rabbi Yehoshua. With a known order, spot first is impure and hair first pure, on any view. The flags are as above. The first tanna rules the doubt impure; Rabbi Yehoshua says “dim”, which Rabba explains as pure. The Gemara cites it to show that Rabbi Yehoshua follows the presumptive status of the body. -/
namespace Talmud.DimSpotAndWhiteHair
open Catalog

def words : List String := ["אבל", "היכא", "דליכא", "חזקה", "דממונא", "אזיל", "רבי", "יהושע", "בתר", "חזקה", "דגופא", "דתניא", "אם", "בהרת", "קודם", "לשער", "לבן", "טמא", "אם", "שער", "לבן", "קודם", "לבהרת", "טהור", "ספק", "טמא", "ור'", "יהושע", "אומר", "כהה", "מאי", "כהה", "אמר", "רבה", "כהה", "טהור"]

abbrev impure (known spotFirst yehoshua : Bool) := if known then spotFirst else !yehoshua

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 27).take 3 = ["יהושע", "אומר", "כהה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 33).take 3 = ["רבה", "כהה", "טהור"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 12).take 12 = ["אם", "בהרת", "קודם", "לשער", "לבן", "טמא", "אם", "שער", "לבן", "קודם", "לבהרת", "טהור"]) ∧
    (impure true true y = true ∧ impure true false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 23).take 3 = ["טהור", "ספק", "טמא"]) ∧
    (impure false s false = true ∧ impure false s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DimSpotAndWhiteHair
