import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TwoWageRules
open Catalog
set_option autoImplicit false

def duties (p : Person) (r d n : Prop) := p=«rava» ∧ (d ∧ (n ↔ ¬r))

def attribution5 : List String := ["אמר", "רבא", "האי", "תנא", "תנא", "דבי", "ר'", "ישמעאל", "הוא", "דתנא", "דבי", "ר'", "ישמעאל", "אחד", "שכר", "אדם", "ואחד", "שכר", "בהמה", "ואחד", "שכר", "כלים", "יש", "בו", "משום", "ביומו", "תתן", "שכרו", "ומשום", "לא", "תלין", "גר", "תושב", "יש", "בו", "משום", "ביומו", "תתן", "שכרו", "ואין", "בו", "משום", "בל", "תלין"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution5.drop 4).take 4 = ["תנא", "דבי", "ר'", "ישמעאל"]) else
  false

theorem diagnose (r d n : Prop) (x : duties «rava» r d n) : (participant «rabbi-yishmael-b-elisha» = true) ∧
    (((d ∧ ¬n) ↔ r) ∧ (n → d)) := by
  refine ⟨by decide, ?_⟩
  unfold duties at *
  grind

theorem comparison (r d n u e f : Prop) (x : duties «rava» r d n) (y : duties «rava» u e f) : (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((d ↔ e) ∧ ((r ↔ u) ↔ (n ↔ f))) := by
  refine ⟨by decide, ?_⟩
  unfold duties at *
  grind

end Talmud.TwoWageRules
