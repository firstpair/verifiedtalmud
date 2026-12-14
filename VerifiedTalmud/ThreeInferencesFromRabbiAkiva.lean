import VerifiedTalmud.Catalog
/-! 5b:1. Three: leaven is removed only by burning; kindling on Shabbat is a separate labor; and permission to kindle for a need does not extend to kindling without need. For Rabbi Akiva no: permission for a need does not extend beyond it. Flags: kindling for a need, Rabbi Akiva’s view. -/
namespace Talmud.ThreeInferencesFromRabbiAkiva
open Catalog

def words : List String := ["שמע", "מינה", "מדרבי", "עקיבא", "תלת", "שמע", "מינה", "אין", "ביעור", "חמץ", "אלא", "שריפה", "ושמע", "מינה", "הבערה", "לחלק", "יצאת", "ושמע", "מינה", "לא", "אמרינן", "הואיל", "והותרה", "הבערה", "לצורך", "הותרה", "נמי", "שלא", "לצורך:"]

abbrev permittedFire (needed akivaView : Bool) : Bool := needed || !akivaView
abbrev inferences : List Bool := [true, true, true]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 2).take 3 = ["מדרבי", "עקיבא", "תלת"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["שמע", "מינה", "מדרבי", "עקיבא", "תלת"]) ∧
    (inferences.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 19).take 10 = ["לא", "אמרינן", "הואיל", "והותרה", "הבערה", "לצורך", "הותרה", "נמי", "שלא", "לצורך:"]) ∧
    (permittedFire true a = true ∧ permittedFire false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThreeInferencesFromRabbiAkiva
