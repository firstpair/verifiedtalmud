import VerifiedTalmud.Catalog
/-! 4:8:6. Said. His intent. -/
namespace Talmud.DependsOnHisIntent
open Catalog

def words : List String := ["אָמַר", "מַה", "שֶׁלְּמַטָּן", "תְּרוּמָה", "מַה", "שֶׁלְּמַעֲלָן", "חוּלִין", "מַה", "שֶׁלְּמַטָּן", "חוּלִין", "וּמַה", "שֶׁלְּמַעֲלָן", "תְּרוּמָה.", "לְדַעְתּוֹ", "הַדָּבָר", "תָּלוּי.", "וְאוֹף", "בְּמִקְוֶה", "כֵן.", "אָמַר", "מַה", "שֶׁלְּמַטָּן", "קִיוֶויהָ", "כְּשֵׁירָה.", "מַה", "שֶׁלְּמַעֲלָן", "קִיוֶייהָ", "פְּסוּלָה.", "מַה", "שֶׁלְּמַטָּן", "קִיוֶייהָ", "פְּסוּלָה", "וּמַה", "שֶׁלְּמַעֲלָן", "קִיוֶייהָ", "כְּשֵׁירָה", "לְדַעְתּוֹ", "הַדָּבָר", "תָּלוּי."]

abbrev intent4765 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 7 = ["אָמַר", "מַה", "שֶׁלְּמַטָּן", "תְּרוּמָה", "מַה", "שֶׁלְּמַעֲלָן", "חוּלִין"]) ∧
    (intent4765 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 3 = ["לְדַעְתּוֹ", "הַדָּבָר", "תָּלוּי."]) ∧
    (intent4765 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DependsOnHisIntent
