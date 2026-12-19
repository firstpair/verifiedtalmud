import VerifiedTalmud.Catalog
/-! 2a:5–6. Not needed. Rabba. -/
namespace Talmud.GetInLandOfIsrael
open Catalog

def paragraph5 : List String := ["המביא", "גט", "בארץ", "ישראל", "אינו", "צריך", "שיאמר", "בפני", "נכתב", "ובפני", "נחתם", "ואם", "יש", "עליו", "עוררים", "יתקיים", "בחותמיו:"]
def paragraph6 : List String := ["גמ׳", "מ\"ט", "רבה", "אמר"]

def words : List String := paragraph5 ++ paragraph6
abbrev declare5354 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 19).take 1 = ["רבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 7 = ["המביא", "גט", "בארץ", "ישראל", "אינו", "צריך", "שיאמר"]) ∧
    (declare5354 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 18).take 3 = ["מ\"ט", "רבה", "אמר"]) ∧
    (declare5354 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GetInLandOfIsrael
