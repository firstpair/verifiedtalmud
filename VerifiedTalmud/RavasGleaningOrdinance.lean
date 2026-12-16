import VerifiedTalmud.Catalog
/-! 12a:15. The introduction leads into 12b. The sharecropper’s son in the example lacks ordinary capacity to acquire, so without a special rule this route is unavailable. The continuation grants capacity for gleanings. The grant changes the result precisely for someone who lacked ordinary capacity. -/
namespace Talmud.RavasGleaningOrdinance
open Catalog

def words : List String := ["אלא", "אמר", "רבא"]

abbrev canAcquire145 (ordinary special : Bool) := ordinary || special

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) ∧
    (canAcquire145 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אלא", "אמר", "רבא"]) ∧
    (canAcquire145 o true ≠ canAcquire145 o false ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavasGleaningOrdinance
