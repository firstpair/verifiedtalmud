import VerifiedTalmud.Catalog
/-! 47b:13. Keep Mavrakhta as the arrival town and the people of Mehoza as the prospective purchasers. In the aligned account the town lies outside ordinary reach. Compare reach with and without an effective eruv, separately from permission to purchase. -/
namespace Talmud.RavasPermissionForTheRamsAtMavrakhta
open Catalog

def words : List String := ["הנהו", "דכרי", "דאתו", "למברכתא", "שרא", "להו", "רבא", "לבני", "מחוזא", "למיזבן", "מינייהו"]

abbrev teacher := «rava»
abbrev destination := words[3]?
abbrev buyers := (words.drop 7).take 2
abbrev reachable (ordinary eruv : Bool) := ordinary || eruv

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["הנהו", "דכרי", "דאתו", "למברכתא"] ∧
     (words.drop 4).take 7 = ["שרא", "להו", "רבא", "לבני", "מחוזא", "למיזבן", "מינייהו"]) ∧
    (teacher = «rava» ∧ destination = some "למברכתא" ∧ buyers = ["לבני","מחוזא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 4).take 7 = ["שרא", "להו", "רבא", "לבני", "מחוזא", "למיזבן", "מינייהו"]) ∧
    (reachable o true ≠ reachable o false ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavasPermissionForTheRamsAtMavrakhta
