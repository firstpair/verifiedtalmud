import VerifiedTalmud.Catalog
/-! 108b:1–2. Not fulfilled. Different. -/
namespace Talmud.OxBecameImpure
open Catalog

def paragraph1 : List String := ["גמ׳", "והא", "אמרת", "רישא", "שור", "במנה", "והביא", "שנים", "במנה", "לא", "יצא"]
def paragraph2 : List String := ["שור", "זה", "ונסתאב", "שאני:"]

def words : List String := paragraph1 ++ paragraph2
abbrev fulfilled4347 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 7 = ["שור", "במנה", "והביא", "שנים", "במנה", "לא", "יצא"]) ∧
    (fulfilled4347 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 4 = ["שור", "זה", "ונסתאב", "שאני:"]) ∧
    (fulfilled4347 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxBecameImpure
