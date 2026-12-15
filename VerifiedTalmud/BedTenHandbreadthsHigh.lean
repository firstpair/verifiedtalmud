import VerifiedTalmud.Catalog
/-! 20b:12. The variable h is the height in handbreadths of the space under the bed. A space lower than ten handbreadths falls short of a tent, so it should not separate him from the roofing. The variable is as before. Shmuel interprets the mishna as speaking of a bed ten handbreadths high, which lacks nothing and is a tent. -/
namespace Talmud.BedTenHandbreadthsHigh
open Catalog

def words : List String := ["גמ׳", "והא", "ליכא", "עשרה", "תרגמא", "שמואל", "במטה", "עשרה"]

abbrev deficit (height : Nat) : Nat := 10 - height

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 1 = ["שמואל"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 1).take 3 = ["והא", "ליכא", "עשרה"]) ∧
    (h < 10 → deficit h > 0) := by
  refine ⟨by decide, ?_⟩
  unfold deficit
  omega

theorem consequence (h : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 4 = ["תרגמא", "שמואל", "במטה", "עשרה"]) ∧
    (h ≥ 10 → deficit h = 0) := by
  refine ⟨by decide, ?_⟩
  unfold deficit
  omega

end Talmud.BedTenHandbreadthsHigh
