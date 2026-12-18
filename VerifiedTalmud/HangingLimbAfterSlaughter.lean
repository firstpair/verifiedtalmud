import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 73b:12. Rav Yosef says to hold Rav Yitzḥak bar Yosef’s ruling, which Rabba bar bar Ḥana supports: slaughter does not permit a hanging limb (first flag). Limbs and flesh hanging from a domestic animal, wild animal or bird remain forbidden after slaughter; flesh not hanging follows the slaughter. -/
namespace Talmud.HangingLimbAfterSlaughter
open Catalog

def words : List String := ["אמר", "רב", "יוסף", "נקוט", "דרב", "יצחק", "בר", "יוסף", "בידך", "דרבה", "בר", "בר", "חנה", "קאי", "כוותיה", "דתניא", "(שמות", "כב,", "ל)", "ובשר", "בשדה", "טרפה", "לא", "תאכלו", "להביא", "האבר", "והבשר", "המדולדלין", "בבהמה", "ובחיה", "ובעוף", "ושחטן", "שהן", "אסורין", "ואמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן"]

abbrev slaughterPermits (hangingLimb properSlaughter : Bool) := properSlaughter && !hangingLimb

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 4 = ["אמר", "רב", "יוסף", "נקוט"]) else
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 4).take 4 = ["דרב", "יצחק", "בר", "יוסף"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 9).take 4 = ["דרבה", "בר", "בר", "חנה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 39).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 3).take 6 = ["נקוט", "דרב", "יצחק", "בר", "יוסף", "בידך"]) ∧
    (slaughterPermits true s = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 27).take 4 = ["המדולדלין", "בבהמה", "ובחיה", "ובעוף"]) ∧
    (slaughterPermits false s = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HangingLimbAfterSlaughter
