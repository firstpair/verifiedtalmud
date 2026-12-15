import VerifiedTalmud.Catalog
/-! 15a:23. Rav Ashi teaches the statements in his own version, beginning with Rav Huna. The model marks the pair (teacher, quoted sage) that this version introduces. In Rav Ashi’s version the first statement quoted is Rav Huna’s. The claim says that any sage quoted by Rav Ashi in this version is Rav Huna. -/
namespace Talmud.RavAshiTeachesRavHuna
open Catalog

def words : List String := ["רב", "אשי", "מתני", "הכי", "אמר", "רב", "הונא"]

abbrev teachesVersion (teacher : Person) (quoted : Person) : Bool := decide (teacher = «rav-ashi») && decide (quoted = «rav-huna»)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "מתני"]) else
  if p = «rav-huna» then decide ((words.drop 4).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 4 = ["רב", "אשי", "מתני", "הכי"]) ∧
    (teachesVersion «rav-ashi» «rav-huna» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 4).take 3 = ["אמר", "רב", "הונא"]) ∧
    (∀ p : Person, teachesVersion «rav-ashi» p = true → p = «rav-huna») := by
  refine ⟨by decide, ?_⟩
  intro p h
  simp [teachesVersion] at h
  exact h

end Talmud.RavAshiTeachesRavHuna
