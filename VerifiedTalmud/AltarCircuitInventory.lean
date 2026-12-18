import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sukkah 43b:10-11. Rav Nahman transmits willow and Rabbi Elazar is cited for lulav in the same circuit schedule.
MODEL: Count circuits over n ordinary days and one seventh day. Assume a single identification throughout and separate willow and lulav totals, without deciding which report prevails.
-/
namespace Talmud.AltarCircuitInventory
open Catalog

def test (v : Person) (n x y : Nat) := (v=«rav-nachman-b-yaakov» ∧ x=n+7 ∧ y=0) ∨ (v=«rabbi-elazar-b-pedat» ∧ y=n+7 ∧ x=0)

def attribution10 : List String := ["איתיביה", "אביי", "בכל", "יום", "מקיפין", "את", "המזבח", "פעם", "אחת", "ואותו", "היום", "שבע", "פעמים", "מאי", "לאו", "בערבה", "לא", "בלולב", "והא", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "בערבה", "א\"ל", "הוא", "אמר", "לך", "בערבה", "ואנא", "אמינא", "בלולב", "אתמר", "ר'", "אלעזר", "אומר", "בלולב", "רב", "שמואל", "[בר", "נתן]", "אמר", "ר'", "חנינא", "בערבה", "וכן", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "בערבה"]
def attribution11 : List String := ["א\"ל", "רבא", "לרב", "יצחק", "בריה", "דרבה", "בר", "בר", "חנה", "בר", "אוריא", "תא", "ואימא", "לך", "מלתא", "מעליתא", "דהוה", "אמר", "אבוך", "הא", "דתנן", "כל", "היום", "מקיפין", "את", "המזבח", "פעם", "אחת", "ואותו", "היום", "מקיפין", "את", "המזבח", "שבע", "פעמים", "הכי", "אמר", "אבוך", "משמיה", "דר'", "אלעזר", "בלולב"]

def participant (p : Person) : Bool :=
  if p = «abaye» then decide ((attribution10.drop 1).take 1 = ["אביי"]) else
  if p = «rabbah-b-avuha» then decide ((attribution10.drop 23).take 5 = ["רבה", "בר", "אבוה", "בערבה", "א\"ל"]) else
  if p = «rebbi-samuel-b-natan» then decide ((attribution10.drop 40).take 4 = ["רב", "שמואל", "[בר", "נתן]"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution10.drop 45).take 2 = ["ר'", "חנינא"]) else
  if p = «rava» then decide ((attribution11.drop 1).take 1 = ["רבא"]) else
  if p = «rav-yitzhak-son-of-rabbah-bar-bar-hana» then decide ((attribution11.drop 2).take 7 = ["לרב", "יצחק", "בריה", "דרבה", "בר", "בר", "חנה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution11.drop 5).take 4 = ["דרבה", "בר", "בר", "חנה"]) else
  false

theorem criterion (n x y : Nat) (h : test «rav-nachman-b-yaakov» n x y ∨ test «rabbi-elazar-b-pedat» n x y) :
    (participant «abaye» = true ∧
     participant «rabbah-b-avuha» = true ∧
     participant «rebbi-samuel-b-natan» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rava» = true ∧
     participant «rav-yitzhak-son-of-rabbah-bar-bar-hana» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (x+y=n+7 ∧ (x=0 ↔ 0<y)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-nachman-b-yaakov»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (n x y : Nat) (h : test «rav-nachman-b-yaakov» n x y) :
    (participant «abaye» = true ∧
     participant «rabbah-b-avuha» = true ∧
     participant «rebbi-samuel-b-natan» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «rava» = true ∧
     participant «rav-yitzhak-son-of-rabbah-bar-bar-hana» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (test «rabbi-elazar-b-pedat» n y x ∧ ¬test «rabbi-elazar-b-pedat» n x y ∧ (x+y=13 ↔ n=6)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rav-nachman-b-yaakov»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.AltarCircuitInventory
