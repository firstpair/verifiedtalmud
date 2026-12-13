import VerifiedTalmud.Catalog

namespace Talmud.ConstantAttention
open Catalog

/- SOURCE: Shabbat 12a:4.
MODELING: Rabbah bar Rav Huna’s tefillin argument. Make explicit both transfer from one mention to many and the assumption of observance behind the memory inference. -/

def transfer (p : Person) (mentions : Nat) (plate : Prop) (obligation : Prop) := p=«rabbah-b-rav-huna» ∧ (plate ∧ mentions>1 → obligation)

def memory (obligation : Prop) (remembers : Prop) := obligation → remembers

theorem recollectionConclusion (mentions : Nat) (plate : Prop) (obligation : Prop) (remembers : Prop) : transfer «rabbah-b-rav-huna» mentions plate obligation → plate → 1<mentions → memory obligation remembers → remembers := by
  unfold transfer memory at *
  grind

theorem limitOfTransfer (mentions : Nat) : 1<mentions → transfer «rabbah-b-rav-huna» mentions True True ∧ ¬memory True False := by
  unfold transfer memory at *
  grind

end Talmud.ConstantAttention
