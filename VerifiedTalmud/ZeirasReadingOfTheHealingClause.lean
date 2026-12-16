import VerifiedTalmud.Catalog
/-! 5a:19. The passage about flesh contains the healing clause and the person passages lack it. This records the textual comparison. The distinction concerns the cited verses and the homily about humility. It makes no clinical prediction. -/
namespace Talmud.ZeirasReadingOfTheHealingClause
open Catalog

def words : List String := ["א\"ר", "זירא", "בשר", "כתיב", "ביה", "(ויקרא", "יג,", "יח)", "ונרפא", "אדם", "לא", "כתיב", "ביה", "ונרפא"]

abbrev wording363 (flesh : Bool) := if flesh then some "ונרפא" else none

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["א\"ר", "זירא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 5 = ["א\"ר", "זירא", "בשר", "כתיב", "ביה"] ∧
     (words.drop 8).take 6 = ["ונרפא", "אדם", "לא", "כתיב", "ביה", "ונרפא"]) ∧
    (wording363 true = some "ונרפא" ∧ wording363 false = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 9).take 5 = ["אדם", "לא", "כתיב", "ביה", "ונרפא"]) ∧
    ((wording363 f).isSome = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.ZeirasReadingOfTheHealingClause
