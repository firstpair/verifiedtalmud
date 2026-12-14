import VerifiedTalmud.Catalog
/-! 5b:5. Layer 0 is the oil and layer 1 the wine. The first flag marks his touching the oil, the second Rabbi Yoḥanan ben Nuri’s view. He treats the two layers as connected, so the wine is disqualified as well. -/
namespace Talmud.OilFloatingOnWine
open Catalog

def words : List String := ["שמן", "שצף", "ע\"ג", "יין", "מחלוקת", "ר'", "יוחנן", "בן", "נורי", "ורבנן", "דתנן", "שמן", "שצף", "ע\"ג", "יין", "ונגע", "טבול", "יום", "בשמן", "לא", "פסל", "אלא", "שמן", "בלבד", "ר'", "יוחנן", "בן", "נורי", "אומר", "שניהם", "מחוברים", "זה", "לזה"]

abbrev disqualified (touchedOil rybnView : Bool) (layer : Nat) : Bool := touchedOil && (layer == 0 || rybnView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 6).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 19).take 5 = ["לא", "פסל", "אלא", "שמן", "בלבד"]) ∧
    (disqualified true false 0 = true ∧ disqualified true false 1 = false ∧ disqualified false r 0 = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 29).take 4 = ["שניהם", "מחוברים", "זה", "לזה"]) ∧
    (disqualified true true 1 = true ∧ disqualified true true 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OilFloatingOnWine
