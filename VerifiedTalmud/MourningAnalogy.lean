import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 15b:1-3. The proposal that Abba Shaul’s seventh day supplies a precedent for Rav is challenged on the distinction between rabbinic and Torah obligations.
MODEL: Grant the suggested overlap in mourning. A bridge premise transfers it to naziriteship.
-/
namespace Talmud.MourningAnalogy
open Catalog

def argument (sourceView targetView : Person) (mourning naz transfer : Prop) :=
  sourceView=«abba-shaul» ∧ targetView=«rav» ∧ mourning ∧ (transfer → mourning → naz)

theorem needed (b : Prop) :
    (∀ m n, argument «abba-shaul» «rav» m n b → n) ↔ b := by
  constructor
  · intro h; apply Classical.byContradiction; intro k; exact h True False ⟨rfl,rfl,trivial,fun x => (k x).elim⟩
  · exact fun b _ _ h => h.2.2.2 b h.2.2.1

theorem countermodel :
    argument «abba-shaul» «rav» True False False ∧ argument «abba-shaul» «rav» True True False := by
  simp [argument]

end Talmud.MourningAnalogy
