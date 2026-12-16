import VerifiedTalmud.Catalog
/-! 39a:17. The explanation conditions permission on proper spacing. The applicable distance is left as a parameter. The challenge continues on 39b with planting in one bed. For a fixed layout subject only to this spacing test, the minimum and any greater separation qualify. -/
namespace Talmud.ProperSpacingInTheGardenBed
open Catalog

def words : List String := ["מאי", "נזרעין", "דאמר", "רב", "נזרעין", "כהלכתן", "כהלכתן", "תנינא"]

abbrev spacing202 (distance minimum : Nat) := minimum ≤ distance

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 3).take 1 = ["רב"]) else
  false

theorem textualCase (d m : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["מאי", "נזרעין", "דאמר", "רב", "נזרעין", "כהלכתן"]) ∧
    (d < m → ¬ spacing202 d m) := by
  refine ⟨by decide, ?_⟩
  unfold spacing202
  omega

theorem consequence (m extra : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 6).take 2 = ["כהלכתן", "תנינא"]) ∧
    (spacing202 m m ∧ spacing202 (m + extra) m) := by
  refine ⟨by decide, ?_⟩
  unfold spacing202
  omega

end Talmud.ProperSpacingInTheGardenBed
