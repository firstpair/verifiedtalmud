import VerifiedTalmud.Catalog

namespace Talmud.GoldEvidence
open Catalog
set_option autoImplicit false

/- The proposed commodity objection and the already-owned dinars reply.
   Assume the cited exception is the only one considered. -/
def consistent (borrower teacher : Person) (currency owns : Prop) :=
  borrower = «rav» ∧ teacher = «rabbi-chiyya» ∧ (¬currency → owns)

theorem both (hasCoins : Prop) :
    consistent «rav» «rabbi-chiyya» True hasCoins ∧
      consistent «rav» «rabbi-chiyya» False hasCoins ↔ hasCoins := by
  simp [consistent]

theorem inference (hasCoins : Prop) :
    (∀ currency, consistent «rav» «rabbi-chiyya» currency hasCoins → currency) ↔ ¬hasCoins := by
  constructor
  · intro h c
    exact h False ⟨rfl,rfl,fun _ => c⟩
  · intro h c a
    exact Classical.byContradiction (fun nc => h (a.2.2 nc))

theorem repeated (holdings : Nat → Prop) :
    (∃ currency, ¬currency ∧ ∀ i, consistent «rav» «rabbi-chiyya» currency (holdings i))
      ↔ ∀ i, holdings i := by
  constructor
  · rintro ⟨_,no,all⟩ i
    exact (all i).2.2 no
  · exact fun h => ⟨False,id,fun i => ⟨rfl,rfl,fun _ => h i⟩⟩

end Talmud.GoldEvidence
