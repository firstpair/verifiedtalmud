import VerifiedTalmud.Catalog
/-! 13a:15. The first flag records suffering caused to the animal. The second records an explicit scriptural instruction. Abaye answers that Scripture itself commands hamstringing the horses. With that instruction the objection no longer decides the case. -/
namespace Talmud.HamstringingAndSuffering
open Catalog

def words : List String := ["אמר", "מר", "בהמה", "תיעקר", "והא", "איכא", "צער", "בעלי", "חיים", "אמר", "אביי", "אמר", "רחמנא", "(יהושע", "יא,", "ו)", "את", "סוסיהם", "תעקר"]

abbrev permitted (suffering scriptural : Bool) := !suffering || scriptural

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 4).take 5 = ["והא", "איכא", "צער", "בעלי", "חיים"]) ∧
    (permitted s false = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 16).take 3 = ["את", "סוסיהם", "תעקר"]) ∧
    (permitted s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HamstringingAndSuffering
