import VerifiedTalmud.Catalog
/-! 3:1:10. The flag says whether a figure was painted on it. Forbidden. -/
namespace Talmud.PaintedFigureOnTheGround
open Catalog

def words : List String := ["פְּשִׁיטָא", "שֶׁאֵין", "קַרְקַע", "נֶאֱסַר.", "צָר", "צוּרָה", "בְּקַרְקַע", "נֶאֱסַר.", "צָבַע", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "רוּחַ", "חַיִים.", "אִילּוּ", "הִשְׁתַּחֲוֶוה", "לוֹ", "לֹא", "אָסוּר.", "מִפְּנֵי", "שֶׁצְּבָעוֹ", "אָסְרוֹ.", "מִיכָּן", "שֶׁצְּבָעוֹ", "צְרִיכָה."]

abbrev forbidden2596 (figure : Bool) : Bool := figure

theorem textualCase  :
    ((words.drop 0).take 4 = ["פְּשִׁיטָא", "שֶׁאֵין", "קַרְקַע", "נֶאֱסַר."]) ∧
    (forbidden2596 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 4 = ["צָר", "צוּרָה", "בְּקַרְקַע", "נֶאֱסַר."]) ∧
    (forbidden2596 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PaintedFigureOnTheGround
