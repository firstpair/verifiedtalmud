import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 8a:10-11. Naḥman bar Yaakov answers Naḥman son of Ḥisda that the three in fines must be experts and ten lay judges do not suffice.
MODEL: Test availability of a qualified three-member panel selected from a larger pool. Compare a proposed single-expert shortcut.
-/
namespace Talmud.FinesExpertThreshold
open Catalog

def test (v : Person) (asker : Person) (single : Prop) (total lay : Nat) := v=«rav-nachman-b-yaakov» ∧ asker=«rav-nahman-b-hisda» ∧ (lay+3≤total ∨ single ∧ lay<total)

def attribution10 : List String := ["תשלומי", "כפל", "כו':", "שלח", "ליה", "רב", "נחמן", "בר", "רב", "חסדא", "לרב", "נחמן", "בר", "יעקב", "ילמדנו", "רבינו", "דיני", "קנסות", "בכמה", "מאי", "קמיבעיא", "ליה", "הא", "אנן", "תנן", "בשלשה", "אלא", "יחיד", "מומחה", "קמיבעיא", "ליה", "דאין", "דיני", "קנסות", "או", "לא"]
def attribution11 : List String := ["אמר", "ליה", "תניתוה", "תשלומי", "כפל", "ותשלומי", "ארבעה", "וחמשה", "בשלשה", "מאי", "שלשה", "אילימא", "שלשה", "הדיוטות", "האמר", "אבוה", "דאבוך", "משמיה", "דרב", "אפילו", "עשרה", "והן", "הדיוטות", "פסולין", "לדיני", "קנסות", "אלא", "מומחין", "וקאמר", "שלשה:"]

def participant (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((attribution10.drop 8).take 2 = ["רב", "חסדא"]) else
  if p = «rav» then decide ((attribution11.drop 17).take 2 = ["משמיה", "דרב"]) else
  false

theorem criterion (t l : Nat) :
    (participant «rav-chisda» = true ∧
     participant «rav» = true) ∧
    (test «rav-nachman-b-yaakov» «rav-nahman-b-hisda» True t l ∧ ¬test «rav-nachman-b-yaakov» «rav-nahman-b-hisda» False t l ↔ t=l+1 ∨ t=l+2) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-nachman-b-yaakov»,«rav-nahman-b-hisda»] at * <;> grind

theorem boundary (t l k : Nat) :
    (participant «rav-chisda» = true ∧
     participant «rav» = true) ∧
    (test «rav-nachman-b-yaakov» «rav-nahman-b-hisda» False (t+k) (l+k) ↔ test «rav-nachman-b-yaakov» «rav-nahman-b-hisda» False t l) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-nachman-b-yaakov»,«rav-nahman-b-hisda»] at * <;> grind

end Talmud.FinesExpertThreshold
