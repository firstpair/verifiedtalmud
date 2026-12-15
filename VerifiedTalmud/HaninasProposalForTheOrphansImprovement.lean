import VerifiedTalmud.Catalog
/-! 110b:4. Assume proof of the orphans’ contribution. Measure both land and money in units of appraised value. The land proposal here is rejected in 110b:5 in favor of money. Compare the two ordered allocations. -/
namespace Talmud.HaninasProposalForTheOrphansImprovement
open Catalog

def words : List String := ["אייתו", "יתמי", "ראיה", "דאינהו", "אשבחו", "סבר", "רבי", "חנינא", "למימר", "כי", "מסלקינן", "להו", "בארעא", "מסלקינן", "להו"]

abbrev speaker := «rabbi-chanina-b-chama»
abbrev award (land : Bool) (gain : Nat) := if land then (gain,0) else (0,gain)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 6).take 2 = ["רבי", "חנינא"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 5 = ["אייתו", "יתמי", "ראיה", "דאינהו", "אשבחו"] ∧
     (words.drop 5).take 4 = ["סבר", "רבי", "חנינא", "למימר"]) ∧
    (speaker = «rabbi-chanina-b-chama» ∧ (award true g).1 + (award true g).2 = g) := by
  refine ⟨by decide, ?_⟩
  constructor
  · decide
  · simp [award]

theorem consequence (g : Nat) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 12).take 3 = ["בארעא", "מסלקינן", "להו"]) ∧
    (award true g ≠ award false g ↔ g > 0) := by
  refine ⟨by decide, ?_⟩
  simp [award]
  omega

end Talmud.HaninasProposalForTheOrphansImprovement
