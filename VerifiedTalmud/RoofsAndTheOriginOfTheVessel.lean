import VerifiedTalmud.Catalog
/-! 91a:6. Expand the abbreviated mishna from the aligned text. Track location at the onset of Shabbat. Restrict movement to the three named outdoor domains. A vessel initially inside the house retains that origin. -/
namespace Talmud.RoofsAndTheOriginOfTheVessel
open Catalog

def words : List String := ["ר\"ש", "אומר", "אחד", "גגין", "וכו':"]

inductive Origin where | roof | courtyard | enclosure | house deriving DecidableEq
abbrev shared (o : Origin) := o != .house

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ר\"ש", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 2).take 3 = ["אחד", "גגין", "וכו':"]) ∧
    (shared .roof = shared .courtyard ∧ shared .courtyard = shared .enclosure ∧ shared .roof = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Origin) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 5 = ["ר\"ש", "אומר", "אחד", "גגין", "וכו':"]) ∧
    (shared o = false ↔ o = .house) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RoofsAndTheOriginOfTheVessel
