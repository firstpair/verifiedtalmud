import VerifiedTalmud.Catalog
/-! 54b:7–8. Animal tithe is compared with grain tithe, which is not taken from one kind for another. Count animals as they pass. The tenth follows nine. -/
namespace Talmud.CattleAndFlockTithe
open Catalog

def paragraph7 : List String := ["מתקיף", "לה", "רב", "הונא", "בריה", "דרב", "נחמן", "אימא", "לערבו", "לבקר", "בצאן", "אמר", "ליה", "מר", "זוטרא", "בריה", "דרב", "נחמן", "לרבא", "אית", "ליה", "נמי", "העשירי"]
def paragraph8 : List String := ["איכא", "דאמרי", "אמר", "רבא", "בלא", "עשירי", "נמי", "לא", "מצית", "אמרת", "בקר", "וצאן", "מתעשרין", "מזה", "על", "זה", "דאיתקש", "מעשר", "בהמה", "למעשר", "דגן", "מה", "מעשר", "דגן", "ממין", "על", "שאינו", "מינו", "לא", "אף", "מעשר", "בהמה", "ממין", "על", "שאינו", "מינו", "לא"]

def words : List String := paragraph7 ++ paragraph8
abbrev tithedTogether (sameKind : Bool) := sameKind

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra-b-rav-nachman» then decide ((words.drop 13).take 5 = ["מר", "זוטרא", "בריה", "דרב", "נחמן"]) else
  if p = «rava» then decide ((words.drop 18).take 1 = ["לרבא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rava» = true ∧
     (words.drop 44).take 16 = ["מה", "מעשר", "דגן", "ממין", "על", "שאינו", "מינו", "לא", "אף", "מעשר", "בהמה", "ממין", "על", "שאינו", "מינו", "לא"]) ∧
    (tithedTogether s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    (inPassage «mar-zutra-b-rav-nachman» = true ∧
     inPassage «rava» = true ∧
     (words.drop 19).take 4 = ["אית", "ליה", "נמי", "העשירי"]) ∧
    (n = 9 → n + 1 = 10) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CattleAndFlockTithe
