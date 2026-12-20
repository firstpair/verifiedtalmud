import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 75b:13. Following the aligned gloss on full length, compare one foreleg and one hind leg with both of each. Use counts at most two. Preserve the alternative attribution to Aḥai or Aḥa. Count distinct forelegs and hind legs moved. The two possible distributions give the same comparison between the views. -/
namespace Talmud.TheDistanceAnAnimalMoves
open Catalog

def words : List String := ["לימא", "כתנאי", "כיצד", "במסירה", "אחזה", "בטלפה", "בשערה", "באוכף", "שעליה", "בשליף", "שעליה", "בפרומביא", "שבפיה", "בזוג", "שבצוארה", "קנאה", "כיצד", "במשיכה", "קורא", "לה", "והיא", "באה", "או", "שהכישה", "במקל", "ורצתה", "לפניו", "כיון", "שעקרה", "יד", "ורגל", "קנאה", "רבי", "אחי", "ואמרי", "לה", "ר'", "אחא", "אומר", "עד", "שתהלך", "מלא", "קומתה"]


def minimum (fore hind threshold : Nat) := threshold ≤ fore ∧ threshold ≤ hind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ahai-animal-motion» then decide ((words.drop 32).take 6 = ["רבי", "אחי", "ואמרי", "לה", "ר'", "אחא"]) else
  false

theorem twoThresholds (f h : Nat) :
    (inPassage «rabbi-ahai-animal-motion» = true ∧
     (words.drop 27).take 16 = ["כיון", "שעקרה", "יד", "ורגל", "קנאה", "רבי", "אחי", "ואמרי", "לה", "ר'", "אחא", "אומר", "עד", "שתהלך", "מלא", "קומתה"]) ∧
    (f ≤ 2 → h ≤ 2 → ((minimum f h 1 ∧ ¬minimum f h 2) ↔ 0 < f ∧ 0 < h ∧ (f = 1 ∨ h = 1))) := by
  refine ⟨by decide, ?_⟩
  unfold minimum
  omega

theorem threeLegs (f h : Nat) :
    (inPassage «rabbi-ahai-animal-motion» = true ∧
     (words.drop 39).take 4 = ["עד", "שתהלך", "מלא", "קומתה"]) ∧
    (f ≤ 2 → h ≤ 2 → f + h = 3 → minimum f h 1 ∧ ¬minimum f h 2) := by
  refine ⟨by decide, ?_⟩
  unfold minimum
  omega

end Talmud.TheDistanceAnAnimalMoves
