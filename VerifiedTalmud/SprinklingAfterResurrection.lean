import VerifiedTalmud.Catalog
/-! 70b:9. Treat the third and seventh days as one proposed schedule. Both versions defer the answer. The second mentions the arrival of Moses. Neither selects a schedule. -/
namespace Talmud.SprinklingAfterResurrection
open Catalog

def words : List String := ["מתים", "לעתיד", "לבא", "צריכין", "הזאה", "שלישי", "ושביעי", "או", "אין", "צריכין", "אמר", "להן", "לכשיחיו", "נחכם", "להן", "איכא", "דאמרי", "לכשיבא", "משה", "רבינו", "עמהם"]

abbrev schedule (needed : Bool) : List Nat := if needed then [3,7] else []
abbrev deferred : Option Bool := none

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 18).take 2 = ["משה", "רבינו"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 3).take 7 = ["צריכין", "הזאה", "שלישי", "ושביעי", "או", "אין", "צריכין"]) ∧
    (3 ∈ schedule b ↔ 7 ∈ schedule b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «moses» = true ∧
     (words.drop 12).take 3 = ["לכשיחיו", "נחכם", "להן"] ∧
     (words.drop 17).take 4 = ["לכשיבא", "משה", "רבינו", "עמהם"]) ∧
    (deferred ≠ some false ∧ deferred ≠ some true ∧ schedule true ≠ schedule false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SprinklingAfterResurrection
