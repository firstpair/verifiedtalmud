import VerifiedTalmud.Catalog
/-! 41a:20. A true flag places the furrow in bone and a false flag in flesh. Rava argues that the verse about the scab would otherwise be superfluous. Classify by location only. The depth compared in the verse is not measured here. -/
namespace Talmud.FurrowInFleshNotBlemish
open Catalog

def words : List String := ["רבא", "אמר", "בלא", "שבור", "נמי", "לא", "מצית", "אמרת", "חרוץ", "במקום", "בשר", "הוי", "מומא", "דאי", "סלקא", "דעתך", "הוי", "מומא", "כיון", "דאמר", "גרב", "זהו", "חרס", "מיחרץ", "דכתיב", "(ויקרא", "יג,", "כה)", "ומראהו", "עמוק", "מן", "העור", "כמראה", "חמה", "העמוקה", "מן", "הצל"]

abbrev blemish (inBone : Bool) := inBone

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 11 = ["בלא", "שבור", "נמי", "לא", "מצית", "אמרת", "חרוץ", "במקום", "בשר", "הוי", "מומא"]) ∧
    (blemish false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 4 = ["ומראהו", "עמוק", "מן", "העור"]) ∧
    (blemish a = blemish b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FurrowInFleshNotBlemish
