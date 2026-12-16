import VerifiedTalmud.Catalog
/-! 1:5:5. The passage reads the verse as evidence of practice. Taking blindness as a defect, one blind animal presented for sacrifice is enough to contradict the proposed exclusion. Hold the presentation of a blind animal fixed. Its occurrence is compatible with criticism and supplies no inference of approval. -/
namespace Talmud.TheBlindAnimalAsACounterexample
open Catalog

def words : List String := ["הָיָה", "חָסֵר.", "קִרְיָיא", "אָמַר.", "שֶׁמַּקְרִיבִין", "חָסֵר", "לָעֲבוֹדָה", "זָרָה.", "וְכִי", "תַגִּישׁוּן", "עִוֵּר", "לִזְבּוֹחַ", "אֵין", "רָע.", "הָדָא", "אָמְרָה.", "שֶׁמַּקְרִיבִין", "חָסֵר", "לָעֲבוֹדָה", "זָרָה."]

abbrev instance989 (blind offered : Bool) := blind && offered

theorem textualCase (b o : Bool) :
    ((words.drop 0).take 8 = ["הָיָה", "חָסֵר.", "קִרְיָיא", "אָמַר.", "שֶׁמַּקְרִיבִין", "חָסֵר", "לָעֲבוֹדָה", "זָרָה."]) ∧
    (instance989 b o = true ↔ ¬ (o = true → b = false)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases o <;> decide

theorem consequence (approved : Bool) :
    ((words.drop 8).take 6 = ["וְכִי", "תַגִּישׁוּן", "עִוֵּר", "לִזְבּוֹחַ", "אֵין", "רָע."]) ∧
    (instance989 true true = true ∧ (instance989 true true && approved) = approved) := by
  refine ⟨by decide, ?_⟩
  cases approved <;> decide

end Talmud.TheBlindAnimalAsACounterexample
