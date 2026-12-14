import VerifiedTalmud.Catalog
/-! 12b:1–3. The flags mark the rival of a girl who refused, of an aylonit, and of a divorcee whom the husband remarried. Each case alone permits the rival. Each of the three categories, minor, pregnant and nursing, is counted once. -/
namespace Talmud.RivalsPermittedAndThreeWomen
open Catalog

def paragraph1 : List String := ["הלכתא", "צרת", "אילונית", "מותרת", "ואפי'", "הכיר", "בה", "ואפילו", "צרת", "בתו", "אילונית"]
def paragraph2 : List String := ["ואלא", "הא", "דקתני", "שנמצאו", "תני", "שהיו", "כי", "אתא", "רבין", "אמר", "ר'", "יוחנן", "אחת", "צרת", "ממאנת", "ואחת", "צרת", "אילונית", "ואחת", "צרת", "מחזיר", "גרושתו", "כולן", "מותרות"]
def paragraph3 : List String := ["תני", "רב", "ביבי", "קמיה", "דרב", "נחמן", "שלש", "נשים", "משמשות", "במוך", "קטנה", "מעוברת", "ומניקה", "קטנה", "שמא", "תתעבר", "ושמא", "תמות", "מעוברת", "שמא", "תעשה", "עוברה", "סנדל", "מניקה", "שמא", "תגמול", "בנה", "וימות"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev rivalPermitted (refuser aylonit remarried : Bool) := refuser || aylonit || remarried

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 19).take 1 = ["רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  if p = «rav-bivi» then decide ((words.drop 36).take 2 = ["רב", "ביבי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 39).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (r a m : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 23).take 12 = ["אחת", "צרת", "ממאנת", "ואחת", "צרת", "אילונית", "ואחת", "צרת", "מחזיר", "גרושתו", "כולן", "מותרות"]) ∧
    (rivalPermitted r a m = false ↔ r = false ∧ a = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> cases m <;> decide

theorem consequence (k m p n : Nat) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-bivi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 41).take 7 = ["שלש", "נשים", "משמשות", "במוך", "קטנה", "מעוברת", "ומניקה"]) ∧
    (k = 3 → m + p + n = k → m ≤ 1 → p ≤ 1 → n ≤ 1 → m = 1 ∧ p = 1 ∧ n = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RivalsPermittedAndThreeWomen
