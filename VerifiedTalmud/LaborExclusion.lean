import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 96b:15-18. The hidden scroll’s unidentified exception cannot be the labor each reading attributes to the gatherer. Rav Yehuda reports carrying, Rav Aḥa gathering.
MODEL: Encode carrying and gathering as two distinct reserved indices among thirty-nine. Compare compatibility with each report separately.
-/
namespace Talmud.LaborExclusion
open Catalog

def test (v : Person) (exception : Nat) := exception<39 ∧ exception≠(if v=«rav-yehudah-b-yechezkel» then 0 else 1)

def attribution15 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "מקושש", "מעביר", "ארבע", "אמות", "ברה\"ר", "הוה", "במתניתא", "תנא", "תולש", "הוה", "רב", "אחא", "ברבי", "יעקב", "אמר", "מעמר", "הוה"]
def attribution16 : List String := ["למאי", "נפקא", "מינה", "לכדרב", "דאמר", "רב", "מצאתי", "מגלת", "סתרים", "בי", "ר'", "חייא", "וכתוב", "ביה", "איסי", "בן", "יהודה", "אומר", "אבות", "מלאכות", "ארבעים", "חסר", "אחת", "(ואם", "עשאן", "כולם", "בהעלם", "אחת)", "ואינו", "חייב", "אלא", "אחת", "אחת", "ותו", "לא", "והתנן", "אבות", "מלאכות", "ארבעים", "חסר", "אחת", "והוינן", "בה", "מניינא", "למה", "לי", "וא\"ר", "יוחנן", "שאם", "עשאן", "כולם", "בהעלם", "א'", "חייב", "על", "כל", "אחת", "ואחת"]

def participant (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((attribution15.drop 4).take 1 = ["שמואל"]) else
  if p = «rav» then decide ((attribution16.drop 4).take 2 = ["דאמר", "רב"]) else
  if p = «rabbi-chiyya» then decide ((attribution16.drop 10).take 2 = ["ר'", "חייא"]) else
  if p = «issi-b-yehudah» then decide ((attribution16.drop 14).take 3 = ["איסי", "בן", "יהודה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution16.drop 46).take 2 = ["וא\"ר", "יוחנן"]) else
  false

theorem shared (i : Nat) :
    (participant «shmuel-(amora)» = true ∧
     participant «rav» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «issi-b-yehudah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((test «rav-yehudah-b-yechezkel» i ∧ test «rav-aha-b-yaakov» i) ↔ 2≤i ∧ i<39) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yehudah-b-yechezkel»,«rav-aha-b-yaakov»] at * <;> omega

theorem split (i : Nat) :
    (participant «shmuel-(amora)» = true ∧
     participant «rav» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «issi-b-yehudah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    ((test «rav-yehudah-b-yechezkel» i ∧ ¬test «rav-aha-b-yaakov» i) ↔ i=1) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-yehudah-b-yechezkel»,«rav-aha-b-yaakov»] at * <;> omega

end Talmud.LaborExclusion
