import VerifiedTalmud.Catalog
/-! 7:3:3. The flag says whether carried on the back. Permitted. -/
namespace Talmud.WoolAndLinenOnTheBack
open Catalog

def words : List String := ["כֵּינִי", "מַתְנִיתָא.", "טָעַן", "וְהֵזִיעַ", "וְאָמַר", "קוֹנָם", "צֶמֶר", "וּפִשְׁתָּן", "עוֹלִין", "עָלַי.", "אָסוּר", "לִלְבּוֹשׁ", "וּמוּתָּר", "לְהַפְשִׁילָן", "אֲחַרָיו."]

abbrev wear3905 (onBack : Bool) : Bool := onBack

theorem textualCase  :
    ((words.drop 10).take 2 = ["אָסוּר", "לִלְבּוֹשׁ"]) ∧
    (wear3905 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 3 = ["וּמוּתָּר", "לְהַפְשִׁילָן", "אֲחַרָיו."]) ∧
    (wear3905 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WoolAndLinenOnTheBack
