import VerifiedTalmud.Catalog
/-! 22b:8. Use a general festival flag covering Passover and the other festivals. Model only the objection to baking a large quantity, with the strict branch representing Beit Shammai. -/
namespace Talmud.FestivalBakingAndThePassoverSetting
open Catalog

def words : List String := ["מכדי", "משום", "דקטרח", "טרחא", "דלא", "צריך", "הוא", "מאי", "אריא", "פסח", "אפי'", "בשאר", "ימים", "טובים", "נמי", "אין", "הכי", "נמי", "ותנא", "ביו\"ט", "דפסח", "קאי", "תניא", "נמי", "הכי", "ב\"ש", "אומרים", "אין", "אופין", "פת", "מרובה", "ביום", "טוב", "וב\"ה", "מתירין:"]

abbrev objection55 (festival excess : Bool) := festival && excess
abbrev barred55 (strict festival excess : Bool) := strict && objection55 festival excess

theorem textualCase (e : Bool) :
    ((words.drop 7).take 8 = ["מאי", "אריא", "פסח", "אפי'", "בשאר", "ימים", "טובים", "נמי"] ∧
     (words.drop 15).take 3 = ["אין", "הכי", "נמי"]) ∧
    (objection55 true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (f e : Bool) :
    ((words.drop 25).take 10 = ["ב\"ש", "אומרים", "אין", "אופין", "פת", "מרובה", "ביום", "טוב", "וב\"ה", "מתירין:"]) ∧
    (barred55 true f e ≠ barred55 false f e ↔ f = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> decide

end Talmud.FestivalBakingAndThePassoverSetting
