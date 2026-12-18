import VerifiedTalmud.Catalog
/-! 1:6:2. He lived long despite high office. High office shortens life. -/
namespace Talmud.HighOfficeShortensLife
open Catalog

def words : List String := ["הלכה:", "אַף", "עַל", "פִּי", "שֶׁנִּכְנַס", "לִגְדוּלָּה", "הֶאֱרִיךְ", "יָמִים.", "הֲדָא", "אָמְרָה", "שֶׁהַגְּדוּלָּה", "מְקַצֶּרֶת", "יָמִים."]

abbrev shortens2591 (office : Bool) : Bool := office

theorem textualCase  :
    ((words.drop 1).take 7 = ["אַף", "עַל", "פִּי", "שֶׁנִּכְנַס", "לִגְדוּלָּה", "הֶאֱרִיךְ", "יָמִים."]) ∧
    (shortens2591 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 5 = ["הֲדָא", "אָמְרָה", "שֶׁהַגְּדוּלָּה", "מְקַצֶּרֶת", "יָמִים."]) ∧
    (shortens2591 true = true ∧ shortens2591 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HighOfficeShortensLife
