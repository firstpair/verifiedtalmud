import VerifiedTalmud.Catalog
/-! 3:4:9. Contrast eating one at a time with combining items. Read usual eating in the garden as covering both modes in this comparison. Hold the setting fixed and vary only whether the items are combined. -/
namespace Talmud.EatingInTheGardenAndTheCourtyard
open Catalog

def words : List String := ["הָדָא", "דְתֵימַר", "אוֹכֵל", "כְּדַרְכּוֹ", "פָטוּר", "בְעוֹמֵד", "בְּגִינָּה.", "הֵן", "דְּתֵימַר", "אוֹכֵל", "אֶחָד", "אֶחָד", "פָּטוּר", "וְאִם", "צֵירַף", "חַיָיב", "בְּעוֹמֵד", "בְּחָצֵר."]

abbrev due1111 (courtyard together : Bool) := courtyard && together

theorem textualCase (t : Bool) :
    ((words.drop 2).take 5 = ["אוֹכֵל", "כְּדַרְכּוֹ", "פָטוּר", "בְעוֹמֵד", "בְּגִינָּה."] ∧
     (words.drop 9).take 9 = ["אוֹכֵל", "אֶחָד", "אֶחָד", "פָּטוּר", "וְאִם", "צֵירַף", "חַיָיב", "בְּעוֹמֵד", "בְּחָצֵר."]) ∧
    (due1111 true t ≠ due1111 false t ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (c : Bool) :
    ((words.drop 9).take 9 = ["אוֹכֵל", "אֶחָד", "אֶחָד", "פָּטוּר", "וְאִם", "צֵירַף", "חַיָיב", "בְּעוֹמֵד", "בְּחָצֵר."]) ∧
    (due1111 c false ≠ due1111 c true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.EatingInTheGardenAndTheCourtyard
