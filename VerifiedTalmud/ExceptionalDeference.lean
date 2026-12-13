import VerifiedTalmud.Catalog

namespace Talmud.ExceptionalDeference
open Catalog

/- SOURCE: Eruvin 63a:9–11.
MODELING: Start from Rava's general permission for personal judgment by a scholar. Treat the two answers concerning Rav Aha bar Yaakov as alternative exceptions for deference already raised and extraordinary distinction. Compare these exceptions within this argument only. -/

def ordinary (p : Person) (personal : Prop) := p=rava ∧ personal

def discussion (personal : Prop) (raised : Prop) := personal ∧ ¬raised

def distinction (personal : Prop) (eminent : Prop) := personal ∧ ¬eminent

theorem separatingContexts (personal : Prop) (raised : Prop) (eminent : Prop) : ordinary rava personal → (¬(discussion personal raised ↔ distinction personal eminent) ↔ (raised ↔ ¬eminent)) := by
  unfold ordinary discussion distinction at *
  grind

theorem commonException (personal : Prop) (raised : Prop) (eminent : Prop) : ordinary rava personal ∧ ¬discussion personal raised ∧ ¬distinction personal eminent ↔ personal ∧ raised ∧ eminent := by
  unfold ordinary discussion distinction at *
  grind

end Talmud.ExceptionalDeference
