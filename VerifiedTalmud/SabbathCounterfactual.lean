import VerifiedTalmud.Catalog

namespace Talmud.SabbathCounterfactual
open Catalog
set_option autoImplicit false

/- Two distinct conditional claims. No logical relation between
   the distinguished first Sabbath and the pair is initially imposed. -/
def promises (a b : Person) (first pair free redeemed : Prop) :=
  a = «rav» ∧ b = «shimon-bar-yochai» ∧ (first → free) ∧ (pair → redeemed)

theorem independent (u v : Prop) :
    promises «rav» «shimon-bar-yochai» u v u v ∧
    promises «rav» «shimon-bar-yochai» False False u v :=
  ⟨⟨rfl,rfl,id,id⟩,⟨rfl,rfl,False.elim,False.elim⟩⟩

theorem additional_condition (f p : Prop) :
    (∀ x y, promises «rav» «shimon-bar-yochai» f p x y → p → x) ↔ (p → f) := by
  constructor
  · exact fun h => h f p (independent f p).1
  · exact fun h _ _ e hp => e.2.2.1 (h hp)

theorem other_direction (f p : Prop) :
    (∀ x y, promises «rav» «shimon-bar-yochai» f p x y → f → y) ↔ (f → p) := by
  constructor
  · exact fun h => h f p (independent f p).1
  · exact fun h _ _ e hf => e.2.2.2 (h hf)

end Talmud.SabbathCounterfactual
