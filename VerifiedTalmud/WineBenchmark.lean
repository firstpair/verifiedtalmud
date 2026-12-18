import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WineBenchmark
open Catalog
set_option autoImplicit false

def portions (p : Person) (n : Nat) :=
  if p = «rabbi-akiva» then n else 2 * n

def attribution11 : List String := ["אמר", "רב", "יוסף", "שרא", "ליה", "מריה", "לרב", "מנשיא", "בר", "שגובלי", "אנא", "אמריתא", "ניהליה", "אמתני'", "והוא", "אמרה", "אברייתא", "דתנן", "אין", "פוחתין", "לעני", "בגורן", "מחצי", "קב", "חטין", "וקב", "שעורין", "רבי", "מאיר", "אומר", "חצי", "קב", "שעורין", "וקב", "וחצי", "כוסמין", "וקב", "גרוגרות", "או", "מנה", "דבילה", "רבי", "עקיבא", "אומר", "פרס", "וחצי", "לוג", "יין", "ר\"ע", "אומר", "רביעית", "ורביעית", "שמן", "ר\"ע", "אומר", "שמינית", "ושאר", "כל", "הפירות", "אמר", "אבא", "שאול", "כדי", "שימכרם", "ויקח", "בהן", "מזון", "שתי", "סעודות", "ואמר", "רב", "וכן", "לעירוב"]

def participant (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((attribution11.drop 1).take 2 = ["רב", "יוסף"]) else
  if p = «rav-menashya-bar-sheguvlei» then decide ((attribution11.drop 6).take 4 = ["לרב", "מנשיא", "בר", "שגובלי"]) else
  if p = «rabbi-meir» then decide ((attribution11.drop 27).take 2 = ["רבי", "מאיר"]) else
  if p = «abba-shaul» then decide ((attribution11.drop 60).take 2 = ["אבא", "שאול"]) else
  false

theorem ravAlignment (n : Nat) :
    (participant «rav-yosef-b-chiyya» = true ∧
     participant «rav-menashya-bar-sheguvlei» = true ∧
     participant «rabbi-meir» = true ∧
     participant «abba-shaul» = true) ∧
    (portions «rav» n = 2 * n ∧
    (portions «rav» n = portions «rabbi-akiva» n ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [portions, show «rav» ≠ «rabbi-akiva» by decide]
  omega

theorem wineTest (stock n : Nat) :
    (participant «rav-yosef-b-chiyya» = true ∧
     participant «rav-menashya-bar-sheguvlei» = true ∧
     participant «rabbi-meir» = true ∧
     participant «abba-shaul» = true) ∧
    ((portions «rabbi-akiva» n ≤ stock ∧ stock < portions «rav» n) ↔
    n ≤ stock ∧ stock / 2 < n) := by
  refine ⟨by decide, ?_⟩
  simp [portions, show «rav» ≠ «rabbi-akiva» by decide]
  omega

end Talmud.WineBenchmark
