import VerifiedTalmud.Catalog
/-! 41a:22. Rava; the model names him. The flags mark that the meat was put to the fire and that it was fully roasted. Na is meat roasted but not fully; fully roasted meat is never na. -/
namespace Talmud.RavaOnPartlyRoastedLamb
open Catalog

def words : List String := ["אמר", "רבא", "אכלו", "נא"]

abbrev isNa (roasted fullyRoasted : Bool) : Bool := roasted && !fullyRoasted
abbrev speaker : Person := «rava»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבא", "אכלו"]) ∧
    (speaker = «rava») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 2 = ["אכלו", "נא"]) ∧
    (isNa r true = false ∧ isNa true false = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavaOnPartlyRoastedLamb
