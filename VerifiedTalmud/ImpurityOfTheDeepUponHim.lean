import VerifiedTalmud.Catalog
/-! 81b:4. The flag says whether the corpse was known. Only impurity as clear as one upon him counts; unknown impurity of the deep is permitted. -/
namespace Talmud.ImpurityOfTheDeepUponHim
open Catalog

def words : List String := ["וטומאת", "התהום", "גופא", "היכא", "כתיבא", "אמר", "ר\"א", "אמר", "קרא", "(במדבר", "ו,", "ט)", "וכי", "ימות", "מת", "עליו", "במחוורת", "עליו"]

abbrev permitted2393 (known : Bool) : Bool := !known

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 5).take 2 = ["אמר", "ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["וטומאת", "התהום", "גופא", "היכא", "כתיבא"]) ∧
    (permitted2393 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 12).take 6 = ["וכי", "ימות", "מת", "עליו", "במחוורת", "עליו"]) ∧
    (permitted2393 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpurityOfTheDeepUponHim
