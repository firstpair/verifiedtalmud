import VerifiedTalmud.Catalog

namespace Talmud.CharityVisibility
open Catalog

/- SOURCE: Chagigah 5a:12–13.
MODELING: Compare the particular concerns about public embarrassment in Yannai’s example and private suspicion in the school of Sheila. Treat publicity and privacy as complementary. The concerns are conditional and can both be absent. -/

def objection (sourceId : Option Person) (publicGift shame suspicion : Prop) :=
  (sourceId=some «rabbi-yannai» ∧ publicGift ∧ shame) ∨
  (sourceId=none ∧ ¬publicGift ∧ suspicion)

theorem choice (s r : Prop) : (∃ p : Prop, ¬objection (some «rabbi-yannai») p s r ∧ ¬objection none p s r) ↔ ¬(s ∧ r) := by
  unfold objection
  constructor
  · rintro ⟨p,h⟩; grind
  · intro h; exact ⟨r,by grind⟩

theorem unique (s r : Prop) : (∀ p : Prop, (¬objection (some «rabbi-yannai») p s r ∧ ¬objection none p s r) ↔ p) ↔ r ∧ ¬s := by
  unfold objection
  constructor
  · intro h; have x := h True; have y := h False; grind
  · grind

end Talmud.CharityVisibility
