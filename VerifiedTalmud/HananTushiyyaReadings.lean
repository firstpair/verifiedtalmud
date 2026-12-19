import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 26b:8. Rabbi Ḥanan’s first interpretation of tushiyya concerns the strength spent on study. Satan appears in the next reading. The second invokes concealment from Satan and the third sees the world founded on words. The three motifs remain distinct. -/
namespace Talmud.HananTushiyyaReadings
open Catalog

def words : List String := ["א\"ר", "חנן", "למה", "נקרא", "שמה", "תושיה", "מפני", "שהיא", "מתשת", "כחו", "של", "אדם", "דבר", "אחר", "תושיה", "שניתנה", "בחשאי", "מפני", "השטן", "דבר", "אחר", "תושיה", "דברים", "של", "תוהו", "שהעולם", "משותת", "עליהם"]

inductive Reading where
  | weakening | secretGift | insubstantialWords
  deriving DecidableEq
inductive Theme where
  | strength | concealment | worldFoundation
  deriving DecidableEq
def assign : Reading → Theme
  | .weakening => .strength
  | .secretGift => .concealment
  | .insubstantialWords => .worldFoundation

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanan» then decide ((words.drop 0).take 2 = ["א\"ר", "חנן"]) else
  if p = «satan» then decide ((words.drop 17).take 2 = ["מפני", "השטן"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hanan» = true ∧
     inPassage «satan» = true ∧
     (words.drop 2).take 10 = ["למה", "נקרא", "שמה", "תושיה", "מפני", "שהיא", "מתשת", "כחו", "של", "אדם"]) ∧
    (assign .weakening = .strength) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (x y : Reading) :
    (inPassage «rebbi-hanan» = true ∧
     inPassage «satan» = true ∧
     (words.drop 15).take 4 = ["שניתנה", "בחשאי", "מפני", "השטן"] ∧
     (words.drop 22).take 6 = ["דברים", "של", "תוהו", "שהעולם", "משותת", "עליהם"]) ∧
    ((assign .secretGift = .concealment ∧ assign .insubstantialWords = .worldFoundation) ∧ (assign x = assign y ↔ x = y)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> decide

end Talmud.HananTushiyyaReadings
