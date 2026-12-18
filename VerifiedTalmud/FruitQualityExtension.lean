import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 48a:14. Rabbi Yose adds loss of richness to Rabbi Yehoshua’s account of lost flavor and dew without blessing.
MODEL: Compare what would satisfy the two descriptions with the daily affliction held fixed. Silence on richness in the earlier testimony is not denial.
-/
namespace Talmud.FruitQualityExtension
open Catalog

def test (v : Person) (d t r : Prop) := d ∧ t ∧ (v=«rabbi-yehoshua-b-hananyah» ∨ v=«rabbi-yose-b-chalafta» ∧ r)

def attribution14 : List String := ["רשב\"ג", "אומר", "העיד", "ר'", "יהושע", "מיום", "שחרב", "בהימ\"ק", "אין", "יום", "שאין", "בו", "קללה", "ולא", "ירד", "הטל", "לברכה", "וניטל", "טעם", "הפירות", "ר'", "יוסי", "אומר", "אף", "ניטל", "שומן", "הפירות", "ר'", "שמעון", "בן", "אלעזר", "אומר", "הטהרה", "נטלה", "את", "(הטעם", "ואת)", "הריח", "המעשרות", "נטלו", "את", "שומן", "הדגן", "וחכמים", "אומרים", "הזנות", "והכשפים", "כילו", "את", "הכל"]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution14.drop 0).take 1 = ["רשב\"ג"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((attribution14.drop 27).take 4 = ["ר'", "שמעון", "בן", "אלעזר"]) else
  false

theorem criterion (d t r : Prop) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-shimon-b-elazar» = true) ∧
    (test «rabbi-yehoshua-b-hananyah» d t r ∧ ¬test «rabbi-yose-b-chalafta» d t r ↔ d ∧ t ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehoshua-b-hananyah»,«rabbi-yose-b-chalafta»] at * <;> grind

theorem boundary (d t r : Prop) :
    (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-shimon-b-elazar» = true) ∧
    (test «rabbi-yose-b-chalafta» d t r ∨ test «rabbi-yose-b-chalafta» d t (¬r) ↔ test «rabbi-yehoshua-b-hananyah» d t r) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehoshua-b-hananyah»,«rabbi-yose-b-chalafta»] at * <;> grind

end Talmud.FruitQualityExtension
