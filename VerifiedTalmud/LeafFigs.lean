import VerifiedTalmud.Catalog
/-! 1:1:7. Identification of shittin by growth beneath the leaves. Model collections pointwise. -/
namespace Talmud.LeafFigs
open Catalog

def definitionLine : List String := ["אֵילּוּ", "שֶׁהֵן", "יוֹצְאוֹת", "מִתַּחַת", "הֶעָלִין."]

def group (t : Person) (beneath : Nat → Prop) (ids : List Nat) :=
  t = «simeon-b-rebbi-avi» ∧ ∀ i ∈ ids, beneath i

theorem combine (p : Nat → Prop) (a b : List Nat) :
    group «simeon-b-rebbi-avi» p (a ++ b) ↔ group «simeon-b-rebbi-avi» p a ∧ group «simeon-b-rebbi-avi» p b := by
  simp [group]
  grind

theorem outlier (p : Nat → Prop) (l : List Nat) (i : Nat) (h : i ∈ l) (e : ¬ p i) :
    ¬ group «simeon-b-rebbi-avi» p l := fun a => e (a.2 i h)

theorem finalWords : definitionLine.drop 3 = ["מִתַּחַת", "הֶעָלִין."] := by decide

end Talmud.LeafFigs
