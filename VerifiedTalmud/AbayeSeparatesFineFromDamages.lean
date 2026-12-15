import VerifiedTalmud.Catalog
/-! 15a:3. Abaye reads “because he tormented her” as specifying what the fine covers. The model adds separately assessed damages in the same units. Abaye infers two additional heads of damages. With a fixed fifty-sela fine, the total exceeds fifty exactly when at least one assessment is positive. -/
namespace Talmud.AbayeSeparatesFineFromDamages
open Catalog

def words : List String := ["אלא", "אמר", "אביי", "אמר", "קרא", "(דברים", "כב,", "כט)", "תחת", "אשר", "עינה", "מכלל", "דאיכא", "בושת", "ופגם"]

abbrev interpreter : Person := «abaye»
abbrev total (fine shame loss : Nat) := fine + shame + loss

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 8).take 3 = ["תחת", "אשר", "עינה"]) ∧
    (interpreter = «abaye» ∧ total 50 0 0 = 50) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h d : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 4 = ["מכלל", "דאיכא", "בושת", "ופגם"]) ∧
    (total 50 h d > 50 ↔ h > 0 ∨ d > 0) := by
  refine ⟨by decide, ?_⟩
  unfold total; omega

end Talmud.AbayeSeparatesFineFromDamages
