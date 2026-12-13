import VerifiedTalmud.Catalog

namespace Talmud.LaterEnclosure
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 4:1:5.
MODELING: Compare the stated carrying bounds after an enclosure was added, keeping a common walking bound in cubits. Distinguish Hiyya son of Rav's two-thousand report from the extended transfer by throwing. -/

def narrow (walk : Nat) (carry : Nat) := walk≤2000 ∧ carry≤4

def middle (p : Person) (walk : Nat) (carry : Nat) := p=«rav-hiyya-b-rav» ∧ walk≤2000 ∧ carry≤2000

def extended (p : Person) (walk : Nat) (carry : Nat) := p=«rav-hiyya-b-rav» ∧ walk≤2000 ∧ carry≤4000

theorem firstEnlargement (walk : Nat) (carry : Nat) : middle «rav-hiyya-b-rav» walk carry ∧ ¬narrow walk carry ↔ walk≤2000 ∧ 4<carry ∧ carry≤2000 := by
  unfold narrow middle at *
  grind

theorem transferWithoutWalking (walk : Nat) (carry : Nat) : extended «rav-hiyya-b-rav» walk carry → ¬middle «rav-hiyya-b-rav» walk carry → carry>2000 ∧ ¬extended «rav-hiyya-b-rav» carry carry := by
  unfold middle extended at *
  grind

end Talmud.LaterEnclosure
