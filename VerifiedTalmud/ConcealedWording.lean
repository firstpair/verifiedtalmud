import VerifiedTalmud.Catalog
/-! 42b:10. Compare the nouns in the dispute and the cited evidence. -/
namespace Talmud.ConcealedWording
open Catalog

def words : List String := ["אביי", "אמר", "בלוע", "הוי", "רבא", "אמר", "בית", "הסתרים", "הוי", "אמר", "רבא", "מנא", "אמינא", "לה", "דתניא", "אלא", "מפני", "שטומאת", "בית", "הסתרים", "היא"]

def labelOf (p : Person) :=
  if p = «abaye» then (words.drop 2).take 1 else if p = «rava» then (words.drop 6).take 2 else []
def citation := (words.drop 18).take 2
theorem phrase : labelOf «abaye» = ["בלוע"] ∧ labelOf «rava» = ["בית","הסתרים"] ∧
    labelOf «rava» = citation := by decide
theorem matchReport (p : Person) : labelOf p = citation ↔ p = «rava» := by
  by_cases h : p = «abaye»
  · subst p; decide
  by_cases g : p = «rava»
  · subst p; decide
  simp [labelOf,h,g]
  decide

end Talmud.ConcealedWording
