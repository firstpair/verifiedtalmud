import VerifiedTalmud.Catalog
/-! 23a:4. Attribute the delivery-witness view to the tanna Elazar. Isolate the intent requirement from other conditions of validity. The reply treats the writer’s own decision as a concern. Compare the two stages without inferring intent from supervision alone. -/
namespace Talmud.ElazarAndIntentAtTheWritingStage
open Catalog

def words : List String := ["והתניא", "עובד", "כוכבים", "פסול", "ההיא", "ר\"א", "היא", "דאמר", "עדי", "מסירה", "כרתי", "ובעינן", "כתיבה", "לשמה", "והא", "ודאי", "עובד", "כוכבים", "אדעתיה", "דנפשיה", "קעביד"]

abbrev teacher := «rabbi-elazar-b-shamua»
abbrev passes (writingRequired writtenForHer signedForHer : Bool) := if writingRequired then writtenForHer else signedForHer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 5).take 1 = ["ר\"א"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 4).take 10 = ["ההיא", "ר\"א", "היא", "דאמר", "עדי", "מסירה", "כרתי", "ובעינן", "כתיבה", "לשמה"]) ∧
    (teacher = «rabbi-elazar-b-shamua» ∧ passes true false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 11).take 3 = ["ובעינן", "כתיבה", "לשמה"] ∧
     (words.drop 18).take 3 = ["אדעתיה", "דנפשיה", "קעביד"]) ∧
    (passes true w s ≠ passes false w s ↔ w ≠ s) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.ElazarAndIntentAtTheWritingStage
