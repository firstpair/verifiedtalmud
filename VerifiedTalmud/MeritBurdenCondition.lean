import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 32a:5. Rav Yitzhak son of Rav Yehuda explains the appeal to avoid illness by the subsequent burden of presenting merit.
MODEL: Treat the image as a conditional argument only. Let i mean illness, e exemption and m merit adduced. A demand of proof is necessary in the stated case, not a promise of recovery.
-/
namespace Talmud.MeritBurdenCondition
open Catalog

def test (v : Person) (i e m : Prop) := v=«rav-yitzhak-b-rav-yehudah» ∧ ((i ∧ e → m))

def attribution5 : List String := ["אמר", "ר'", "יצחק", "בריה", "דרב", "יהודה", "לעולם", "יבקש", "אדם", "רחמים", "שלא", "יחלה", "שאם", "יחלה", "אומרים", "לו", "הבא", "זכות", "והפטר", "אמר", "מר", "עוקבא", "מאי", "קראה", "(דברים", "כב,", "ח)", "כי", "יפול", "הנופל", "ממנו", "ממנו", "להביא", "ראיה", "תנא", "דבי", "רבי", "ישמעאל", "כי", "יפול", "הנופל", "ממנו", "(ממנו)", "ראוי", "זה", "ליפול", "מששת", "ימי", "בראשית", "שהרי", "לא", "נפל", "והכתוב", "קראו", "נופל", "אלא", "שמגלגלין", "זכות", "על", "ידי", "זכאי", "וחובה", "על", "ידי", "חייב."]

def participant (p : Person) : Bool :=
  if p = «mar-ukva» then decide ((attribution5.drop 20).take 2 = ["מר", "עוקבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution5.drop 35).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem criterion (i e : Prop) :
    (participant «mar-ukva» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (test «rav-yitzhak-b-rav-yehudah» i e True ∧ ¬test «rav-yitzhak-b-rav-yehudah» i e False ↔ i ∧ e) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (i m : Prop) :
    (participant «mar-ukva» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    (test «rav-yitzhak-b-rav-yehudah» i False m ∧ test «rav-yitzhak-b-rav-yehudah» i True m ↔ ¬i ∨ m) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.MeritBurdenCondition
