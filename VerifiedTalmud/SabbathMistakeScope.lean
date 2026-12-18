import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 137a:15-19. Rabbi Meir’s version of Rabbi Joshua’s distinction is explained through the particular actor’s available obligation.
MODEL: Compare the two mistaken cases in the school’s resolution. The personal opportunity implies general availability but the converse is contested. Model exemption under this resolution.
-/
namespace Talmud.SabbathMistakeScope
open Catalog

def test (v w : Person) (p g e : Prop) := v=«rabbi-meir» ∧ w=«rabbi-yehoshua-b-hananyah» ∧ ((p → g) ∧ (e ↔ p))

def attribution15 : List String := ["תני", "ר'", "חייא", "אומר", "היה", "ר\"מ", "לא", "נחלקו", "רבי", "אלעזר", "ורבי", "יהושע", "על", "מי", "שהיו", "לו", "ב'", "תינוקות", "א'", "למול", "בע\"ש", "וא'", "למול", "בשבת", "ושכח", "ומל", "את", "של", "ע\"ש", "בשבת", "שהוא", "חייב"]
def attribution16 : List String := ["על", "מה", "נחלקו", "על", "מי", "שהיו", "לו", "ב'", "תינוקות", "א'", "למול", "אחר", "השבת", "וא'", "למול", "בשבת", "ושכח", "ומל", "של", "אחר", "השבת", "בשבת", "שר\"א", "מחייב", "חטאת", "ור'", "יהושע", "פוטר"]
def attribution18 : List String := ["אמרי", "דבי", "ר'", "ינאי", "רישא", "כגון", "שקדם", "ומל", "של", "שבת", "בע\"ש", "דלא", "ניתנה", "שבת", "לידחות", "סיפא", "ניתנה", "שבת", "לידחות"]
def attribution19 : List String := ["א\"ל", "רב", "אשי", "לרב", "כהנא", "רישא", "נמי", "ניתנה", "שבת", "לידחות", "לגבי", "תינוקות", "דעלמא", "להאי", "גברא", "מיהא", "לא", "איתיהיב:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((attribution15.drop 0).take 3 = ["תני", "ר'", "חייא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution16.drop 22).take 2 = ["שר\"א", "מחייב"]) else
  if p = «rabbi-yannai» then decide ((attribution18.drop 1).take 3 = ["דבי", "ר'", "ינאי"]) else
  if p = «rav-ashi» then decide ((attribution19.drop 0).take 3 = ["א\"ל", "רב", "אשי"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((attribution19.drop 3).take 2 = ["לרב", "כהנא"]) else
  false

theorem criterion (g : Prop) :
    (participant «rabbi-chiyya» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    (test «rabbi-meir» «rabbi-yehoshua-b-hananyah» True g True ∧ test «rabbi-meir» «rabbi-yehoshua-b-hananyah» False g False ↔ g) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (p g : Prop) (q : test «rabbi-meir» «rabbi-yehoshua-b-hananyah» p g False) (h : g) :
    (participant «rabbi-chiyya» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rav-ashi» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    (¬p ∧ test «rabbi-meir» «rabbi-yehoshua-b-hananyah» (¬p) g True ∧ ¬test «rabbi-meir» «rabbi-yehoshua-b-hananyah» p g True) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-meir»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.SabbathMistakeScope
