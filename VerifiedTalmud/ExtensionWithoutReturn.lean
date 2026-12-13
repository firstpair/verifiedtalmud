import VerifiedTalmud.Catalog
/-! 38b:4. The specific ground of invalidity stated by Rava for a small animal. No converse ruling of validity is assumed. -/
namespace Talmud.ExtensionWithoutReturn
open Catalog

def words : List String := ["אמר", "רבא", "הלכתא", "כי", "הא", "מתניתא", "בהמה", "דקה", "שפשטה", "ידה", "ולא", "החזירה", "פסולה"]

def named (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false
def failsHere (extended returned : Bool) := extended && !returned

theorem pattern (a b : Bool) :
    named «rava» = true ∧
    (words.drop 6).take 7 = ["בהמה", "דקה", "שפשטה", "ידה", "ולא", "החזירה", "פסולה"] ∧
    (failsHere a b = true ↔ a = true ∧ b = false) := by
  cases a <;> cases b <;> decide

theorem limit (a : Bool) :
    named «rava» = true ∧
    (words.drop 8).take 4 = ["שפשטה", "ידה", "ולא", "החזירה"] ∧
    (failsHere a true = false) := by
  cases a <;> decide

end Talmud.ExtensionWithoutReturn
