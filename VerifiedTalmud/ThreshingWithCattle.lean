import VerifiedTalmud.Catalog
/-! 2:4:4. The flag says whether he supplies the public. Even with cattle. -/
namespace Talmud.ThreshingWithCattle
open Catalog

def words : List String := ["הֲרֵי", "שֶׁאֵין", "לוֹ", "מַה", "יֹאכַל", "קוֹצֵר", "וּמְעַמֵּר", "וְדָשׁ", "וּבִלְבַד", "שֶׁלֹּא", "יִדּוֹשׁ", "בְּפָרָה.", "בִּמְסַפֵּק", "לְיָחִיד.", "אֲבָל", "בִּמְסַפֵּק", "לָרַבִּים", "דָּשׁ", "וַאֲפִילּוּ", "בְּפָרָה."]

abbrev cattle2654 (forPublic : Bool) : Bool := forPublic

theorem textualCase  :
    ((words.drop 5).take 7 = ["קוֹצֵר", "וּמְעַמֵּר", "וְדָשׁ", "וּבִלְבַד", "שֶׁלֹּא", "יִדּוֹשׁ", "בְּפָרָה."]) ∧
    (cattle2654 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["אֲבָל", "בִּמְסַפֵּק", "לָרַבִּים", "דָּשׁ", "וַאֲפִילּוּ", "בְּפָרָה."]) ∧
    (cattle2654 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreshingWithCattle
