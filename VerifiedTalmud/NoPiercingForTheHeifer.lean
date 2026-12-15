import VerifiedTalmud.Catalog
/-! 58b:11. The flags mark a measurement required by Torah law and a Shabbat-limit measurement. Rabba bar Avuh’s tradition (cited by ר״נ, left unnamed): no piercing for the heifer. Same flags. Measurements of Torah law are exact; the rabbinic Shabbat limit allows piercing. -/
namespace Talmud.NoPiercingForTheHeifer
open Catalog

def words : List String := ["אמר", "ר\"נ", "אמר", "רבה", "בר", "אבוה", "נקיטינן", "אין", "מקדרין", "לא", "בעגלה", "ערופה", "ולא", "בערי", "מקלט", "מפני", "שהן", "של", "תורה:"]

abbrev mayPierce (torahLaw shabbatLimit : Bool) : Bool := shabbatLimit && !torahLaw

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-avuha» then decide ((words.drop 3).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 7).take 5 = ["אין", "מקדרין", "לא", "בעגלה", "ערופה"]) ∧
    (mayPierce true s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbah-b-avuha» = true ∧
     (words.drop 12).take 6 = ["ולא", "בערי", "מקלט", "מפני", "שהן", "של"]) ∧
    (mayPierce false true = true ∧ mayPierce t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.NoPiercingForTheHeifer
