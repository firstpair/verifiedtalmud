import VerifiedTalmud.Catalog
/-! 78b:4. The flags say whether it is the Paschal lamb and whether the meat is pure. Sprinkle. -/
namespace Talmud.MeatImpureFatPure
open Catalog

def words : List String := ["מתני׳", "נטמא", "בשר", "וחלב", "קיים", "אינו", "זורק", "את", "הדם", "נטמא", "החלב", "והבשר", "קיים", "זורק", "את", "הדם", "ובמוקדשים", "אינו", "כן", "אלא", "אע\"פ", "שנטמא", "הבשר", "והחלב", "קיים", "זורק", "את", "הדם:"]

abbrev sprinkle3442 (paschal meatPure : Bool) : Bool := meatPure || !paschal

theorem textualCase  :
    ((words.drop 1).take 8 = ["נטמא", "בשר", "וחלב", "קיים", "אינו", "זורק", "את", "הדם"]) ∧
    (sprinkle3442 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 12 = ["ובמוקדשים", "אינו", "כן", "אלא", "אע\"פ", "שנטמא", "הבשר", "והחלב", "קיים", "זורק", "את", "הדם:"]) ∧
    (sprinkle3442 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeatImpureFatPure
