import VerifiedTalmud.Catalog
/-! 5:6:2. The memory condition only. Keep the field workers and owner separate from passersby. -/
namespace Talmud.RememberedSheaf
open Catalog

def closing : List String := ["עַד", "שֶׁיִּשְׁכְּחוּהוּ", "כָּל", "אָדָם."]

def forgotten (t : Option Person) (owner workers : Prop) (remember : Nat → Prop) :=
  ¬ owner ∧ ¬ workers ∧ (t = some «rabbi-shimon-b-yehudah» → ∀ i, ¬ remember i)

theorem distinction (o w : Prop) (r : Nat → Prop) :
    forgotten none o w r ∧ ¬ forgotten (some «rabbi-shimon-b-yehudah») o w r ↔ ¬ o ∧ ¬ w ∧ ∃ i, r i := by
  simp [forgotten]
  grind

theorem oneDriver (o w : Prop) (r : Nat → Prop) (i : Nat) (h : r i) :
    ¬ forgotten (some «rabbi-shimon-b-yehudah») o w r := fun hf => hf.2.2 rfl i h

theorem quantifier : closing.drop 2 = ["כָּל", "אָדָם."] := by decide

end Talmud.RememberedSheaf
