import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ConcealedFunds
open Catalog

/- SOURCE: Bava Batra 51b:6–7.
MODELING: Rava’s sale and gift cases as reconciled with Judah’s hidden-money distinction. Test acquisition by the wife, independently of produce rights. -/

def concealedFunds (p : Person) (gift : Prop) (hidden : Prop) := p=rava ∧ (gift ∨ ¬hidden)

def attribution7 : List String := ["לא", "קשיא", "כאן", "במעות", "טמונין", "כאן", "במעות", "שאין", "טמונין", "דאמר", "רב", "יהודה", "מעות", "טמונין", "לא", "קנתה", "מעות", "שאינן", "טמונין", "קנתה:"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution7.drop 10).take 2 = ["רב", "יהודה"]) else
  false

theorem criterion (hidden : Prop) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (concealedFunds rava True hidden ∧ ¬concealedFunds rava False hidden ↔ hidden) := by
  refine ⟨by decide, ?_⟩
  unfold concealedFunds at *
  grind

theorem consequence (gift : Prop) (hidden : Prop) : (participant «rav-yehudah-b-yechezkel» = true) ∧
    (¬concealedFunds rava gift hidden ↔ ¬gift ∧ hidden) := by
  refine ⟨by decide, ?_⟩
  unfold concealedFunds at *
  grind

end Talmud.ConcealedFunds
