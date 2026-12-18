import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WalkExample
open Catalog

/- SOURCE: Yoma 86a:11.
MODELING: Yohanan’s own example only. Require both absences together on a continuous walk. The English supplies a background of bodily weakness. -/

def exampleCase (p : Person) (span : Nat) (torah : Prop) (tefillin : Prop) := p=«rabbi-yochanan-b-napacha» ∧ span≥4 ∧ ¬torah ∧ ¬tefillin

def attribution11 : List String := ["רבי", "יוחנן", "אמר", "כגון", "אנא", "דמסגינא", "ארבע", "אמות", "בלא", "תורה", "ובלא", "תפילין", "יצחק", "דבי", "ר'", "ינאי", "אמר", "כל", "שחביריו", "מתביישין", "מחמת", "שמועתו", "(היינו", "חילול", "השם)", "אמר", "רב", "נחמן", "בר", "יצחק", "כגון", "דקא", "אמרי", "אינשי", "שרא", "ליה", "מריה", "לפלניא"]

def participant (p : Person) : Bool :=
  if p = «yitzhak-of-yannais-school» then decide ((attribution11.drop 12).take 2 = ["יצחק", "דבי"]) else
  if p = «rabbi-yannai» then decide ((attribution11.drop 14).take 2 = ["ר'", "ינאי"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((attribution11.drop 26).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  false

theorem jointAbsence (span : Nat) (torah : Prop) (tefillin : Prop) : (participant «yitzhak-of-yannais-school» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rav-nahman-b-yitzhak» = true) ∧
    (span≥4 → (¬exampleCase «rabbi-yochanan-b-napacha» span torah tefillin ↔ torah ∨ tefillin)) := by
  refine ⟨by decide, ?_⟩
  unfold exampleCase at *
  grind

theorem firstApplication (span : Nat) (extra : Nat) (torah : Prop) (tefillin : Prop) : (participant «yitzhak-of-yannais-school» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rav-nahman-b-yitzhak» = true) ∧
    (span<4 → (exampleCase «rabbi-yochanan-b-napacha» (span+extra) torah tefillin ↔ 4-span≤extra ∧ ¬torah ∧ ¬tefillin)) := by
  refine ⟨by decide, ?_⟩
  unfold exampleCase at *
  grind

end Talmud.WalkExample
