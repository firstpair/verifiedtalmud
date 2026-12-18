import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! SOURCE Taanit 7b:6–7. MODELING Compare the logical direction of two separate homiletical readings of withheld rain. No claim about weather or empirical causation. -/
namespace Talmud.DroughtReadings
open Catalog

def account (p : Person) (withheld omission speech : Prop) :=
  (p = «rav-chisda» ∧ (withheld → omission)) ∨ (p = «rabbi-shimon-b-pazzi» ∧ (withheld → speech))
def attribution6 : List String := ["אמר", "רב", "חסדא", "אין", "הגשמים", "נעצרין", "אלא", "בשביל", "ביטול", "תרומות", "ומעשרות", "שנאמר", "ציה", "גם", "חום", "יגזלו", "מימי", "שלג", "מאי", "משמע", "תנא", "דבי", "רבי", "ישמעאל", "בשביל", "דברים", "שצויתי", "אתכם", "בימות", "החמה", "ולא", "עשיתם", "יגזלו", "מכם", "מימי", "שלג", "בימות", "הגשמים"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution6.drop 21).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem difference (w o s : Prop) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    (account «rav-chisda» w o s ∧ ¬account «rabbi-shimon-b-pazzi» w o s ↔ w ∧ o ∧ ¬s) := by
  refine ⟨by decide, ?_⟩
  simp [account,show «rav-chisda» ≠ «rabbi-shimon-b-pazzi» by decide,show «rabbi-shimon-b-pazzi» ≠ «rav-chisda» by decide]
  grind
theorem both (o s : Prop) : (participant «rabbi-yishmael-b-elisha» = true) ∧
    (account «rav-chisda» True o s ∧ account «rabbi-shimon-b-pazzi» True o s ↔ o ∧ s) := by
  refine ⟨by decide, ?_⟩
  simp [account,show «rav-chisda» ≠ «rabbi-shimon-b-pazzi» by decide,show «rabbi-shimon-b-pazzi» ≠ «rav-chisda» by decide]
theorem converse : (participant «rabbi-yishmael-b-elisha» = true) ∧
    (account «rav-chisda» False True True ∧ account «rabbi-shimon-b-pazzi» False True True) := by
  refine ⟨by decide, ?_⟩
  simp [account]

end Talmud.DroughtReadings
