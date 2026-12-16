import VerifiedTalmud.Catalog
/-! 48a:12. Rav Pappa’s question continues on 48b. It asks whether preparing the coals counts as the incense service itself. The dilemma remains unresolved. The branches disagree only in the presence of the specified improper intent. -/
namespace Talmud.IntentWhileRakingTheCoals
open Catalog

def words : List String := ["בעי", "רב", "פפא"]

abbrev invalid271 (preparationCounts improper : Bool) := preparationCounts && improper

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["בעי", "רב", "פפא"]) ∧
    (invalid271 p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 3 = ["בעי", "רב", "פפא"]) ∧
    (invalid271 true i ≠ invalid271 false i ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IntentWhileRakingTheCoals
