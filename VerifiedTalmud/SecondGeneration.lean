import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SecondGeneration
open Catalog
set_option autoImplicit false

/- For the two reported readings only, use true for the second
   generation and true for the sages rather than Eliezer. -/
def admitted (reader : Person) (second sages : Prop) :=
  (¬second ∧ sages) ∨ (second ∧ reader = «rabbah-b-nachmani»)

def attribution11 : List String := ["אמר", "ר\"ש", "לא", "נחלקו", "על", "ולד", "ולד", "שלמים", "ועל", "ולד", "ולד", "תמורה", "שלא", "יקרב", "על", "מה", "נחלקו", "על", "הולד", "ר\"א", "אומר", "לא", "יקרב", "וחכ\"א", "יקרב"]
def attribution12 : List String := ["העיד", "ר'", "יהושע", "ור'", "פפייס", "על", "ולד", "שלמים", "שיקרב", "שלמים", "אמר", "ר'", "פפייס", "אני", "מעיד", "שהיתה", "לנו", "פרה", "של", "זבחי", "שלמים", "ואכלנוה", "בפסח", "ואכלנו", "ולדה", "שלמים", "בחג"]
def attribution13 : List String := ["גמ׳", "א\"ר", "אמי", "א\"ר", "יוחנן", "מ\"ט", "דר\"א", "אמר", "קרא", "(ויקרא", "ג,", "א)", "ואם", "זבח", "שלמים", "קרבנו", "(לי\"י)", "ואם", "ולא", "ולד"]
def attribution14 : List String := ["א\"ל", "ר'", "חייא", "בר", "אבא", "לר'", "אמי", "אלא", "מעתה", "(ויקרא", "ז,", "יב)", "אם", "על", "תודה", "יקריבנו", "ה\"נ", "דאם", "ולא", "ולד", "וכי", "תימא", "ה\"נ", "והתניא", "ולדה", "ותמורתה", "וחילופיה", "מנין", "ת\"ל", "אם", "על", "תודה", "מ\"מ"]
def attribution18 : List String := ["אמר", "רבה", "מסתברא", "לא", "נחלקו", "שלא", "יקרבו", "אלא", "יקרבו", "מ\"ט", "ע\"כ", "לא", "פליג", "ר\"א", "עליה", "דרבנן", "אלא", "בולד", "אבל", "ולד", "ולד", "אקראי", "בעלמא", "הוא"]
def attribution19 : List String := ["ור'", "יהושע", "בן", "לוי", "אמר", "לא", "נחלקו", "שיקרבו", "אלא", "לא", "יקרבו", "מ\"ט", "ע\"כ", "לא", "פליגי", "רבנן", "עליה", "דר\"א", "אלא", "בולד", "אבל", "ולד", "ולד", "מתוך", "מעשיה", "ניכרת", "מחשבתו", "דלגדל", "קא", "בעי", "ליה"]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution11.drop 1).take 1 = ["ר\"ש"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution11.drop 19).take 1 = ["ר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution12.drop 1).take 2 = ["ר'", "יהושע"]) else
  if p = «rabbi-pappeyas» then decide ((attribution12.drop 10).take 3 = ["אמר", "ר'", "פפייס"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution13.drop 4).take 1 = ["יוחנן"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution14.drop 1).take 4 = ["ר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-ammi» then decide ((attribution14.drop 5).take 2 = ["לר'", "אמי"]) else
  if p = «rabbah-b-nachmani» then decide ((attribution18.drop 1).take 1 = ["רבה"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution19.drop 0).take 4 = ["ור'", "יהושע", "בן", "לוי"]) else
  false

theorem reading_test (g s : Prop) :
    ¬(admitted «rabbah-b-nachmani» g s ↔ admitted «rabbi-yehoshua-b-levi» g s) ↔ g := by
  have h : «rabbi-yehoshua-b-levi» ≠ «rabbah-b-nachmani» := by decide
  unfold admitted
  grind

theorem authority_test (p : Person) (g : Prop) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rabbi-pappeyas» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    ((admitted p g True ↔ admitted p g False) ↔ g) := by
  refine ⟨by decide, ?_⟩
  unfold admitted
  grind

theorem shared_dispute :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rabbi-pappeyas» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbah-b-nachmani» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (∀ s : Prop, admitted «rabbah-b-nachmani» False s ↔
      admitted «rabbi-yehoshua-b-levi» False s) := by
  refine ⟨by decide, ?_⟩
  simp [admitted]

end Talmud.SecondGeneration
