import VerifiedTalmud.Catalog
/-! Zevachim 65a:19–21. SOURCE: the crop and its accompaniment.
MODEL: record positive requirements only. The text's silence on an
additional part is not coded as a prohibition. -/
namespace Talmud.BirdPortions
open Catalog

structure Parts where
  crop : Bool
  feathers : Bool
  gizzard : Bool

def first (s : Parts) := s.crop = true ∧ s.feathers = true
def named (p : Person) (s : Parts) :=
  p = «abba-yosei-b-hanan» ∧ s.crop = true ∧ s.gizzard = true

theorem common (s : Parts) :
    (first s ∧ named «abba-yosei-b-hanan» s) ↔
    (s.crop = true ∧ s.feathers = true ∧ s.gizzard = true) := by
  unfold first named
  grind

theorem alone : ¬first ⟨true,false,false⟩ ∧ ¬named «abba-yosei-b-hanan» ⟨true,false,false⟩ := by
  simp [first,named]

theorem separation : (∃ s, first s ∧ ¬named «abba-yosei-b-hanan» s) ∧
    (∃ s, named «abba-yosei-b-hanan» s ∧ ¬first s) := by
  constructor
  · exact ⟨⟨true,true,false⟩,by simp [first,named]⟩
  · exact ⟨⟨true,false,true⟩,by simp [first,named]⟩

theorem compatible : ∃ s, first s ∧ named «abba-yosei-b-hanan» s :=
  ⟨⟨true,true,true⟩,by simp [first,named]⟩

end Talmud.BirdPortions
