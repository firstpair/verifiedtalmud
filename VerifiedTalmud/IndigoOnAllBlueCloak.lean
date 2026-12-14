import VerifiedTalmud.Catalog
/-! 41b:2–3. Color 0 is tekhelet, 1 white, 2 another dye, 3 indigo. Strings of every color exempt it except indigo, which looks like tekhelet. One should not bring indigo, but if he did it is valid. The flag marks the case after the fact. -/
namespace Talmud.IndigoOnAllBlueCloak
open Catalog

def paragraph2 : List String := ["ת\"ר", "טלית", "שכולה", "תכלת", "כל", "מיני", "צבעונין", "פוטרין", "בה", "חוץ", "מקלא", "אילן"]
def paragraph3 : List String := ["מיתיבי", "טלית", "אין", "פוטר", "בה", "אלא", "מינה", "טלית", "שכולה", "תכלת", "מביא", "תכלת", "וד\"א", "ותולה", "בה", "וקלא", "אילן", "לא", "יביא", "ואם", "הביא", "כשר"]

def words : List String := paragraph2 ++ paragraph3
abbrev fitsAllBlue (color : Nat) : Bool := color != 3
abbrev mayBring (color : Nat) (afterTheFact : Bool) : Bool := color != 3 || afterTheFact

theorem textualCase  :
    ((words.drop 4).take 8 = ["כל", "מיני", "צבעונין", "פוטרין", "בה", "חוץ", "מקלא", "אילן"]) ∧
    (fitsAllBlue 2 = true ∧ fitsAllBlue 0 = true ∧ fitsAllBlue 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 7 = ["וקלא", "אילן", "לא", "יביא", "ואם", "הביא", "כשר"]) ∧
    (mayBring 3 false = false ∧ mayBring 3 true = true ∧ mayBring 0 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndigoOnAllBlueCloak
