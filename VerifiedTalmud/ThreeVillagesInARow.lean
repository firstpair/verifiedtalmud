import VerifiedTalmud.Catalog
/-! 57b:5. Distances are counted in thirds of a cubit: one hundred forty-one and a third cubits is 424 thirds. If the outer two villages are that close, the middle one joins all three. Without a middle village the outer two are not joined at any distance; the inference stands as a refutation of Rav Huna. -/
namespace Talmud.ThreeVillagesInARow
open Catalog

def words : List String := ["תנן", "וכן", "שלשה", "כפרים", "המשולשין", "אם", "יש", "בין", "שנים", "החיצונים", "מאה", "וארבעים", "ואחת", "אמה", "ושליש", "עושה", "אמצעי", "את", "שלשתן", "להיות", "אחד", "טעמא", "דאיכא", "אמצעי", "הא", "ליכא", "אמצעי", "לא", "תיובתא", "דרב", "הונא"]

abbrev joinedVillages (gapInThirds : Nat) (middleVillage : Bool) : Bool := middleVillage && gapInThirds ≤ 424

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 28).take 3 = ["תיובתא", "דרב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 10).take 5 = ["מאה", "וארבעים", "ואחת", "אמה", "ושליש"]) ∧
    (joinedVillages 424 true = true ∧ joinedVillages 425 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (g : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 24).take 4 = ["הא", "ליכא", "אמצעי", "לא"]) ∧
    (joinedVillages g false = false) := by
  refine ⟨by decide, ?_⟩
  simp [joinedVillages]

end Talmud.ThreeVillagesInARow
