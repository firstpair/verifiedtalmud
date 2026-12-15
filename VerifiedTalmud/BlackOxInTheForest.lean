import VerifiedTalmud.Catalog
/-! 7:4:4. Rebbi Eleazar (written לעזר with a full stop, so left unnamed): one seen slaughtering a black ox in a forest is presumed a thief. The first flag marks that scene, the second that he was seen dragging it. Explain it where they saw him dragging the ox; otherwise it might have been lying down and the presumption fails. -/
namespace Talmud.BlackOxInTheForest
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "לָעְזָר.", "רָאוּ", "אוֹתוֹ", "שׁוֹחֵט", "שׁוֹר", "שָׁחוֹר", "בַּיַּעַר", "חֲזָקָה", "גָּנוּב", "הוּא.", "חָשׁ", "לוֹמַר.", "שֶׁמָּא", "רָאוּהוּ", "רָבוּץ.", "תִּיפְתָּר", "בְּשֶׁרָאוּהוּ", "מוֹשֵׁךְ."]

abbrev presumedStolen (blackOxInForest sawDragging : Bool) : Bool := blackOxInForest && sawDragging

theorem textualCase (d : Bool) :
    ((words.drop 3).take 8 = ["רָאוּ", "אוֹתוֹ", "שׁוֹחֵט", "שׁוֹר", "שָׁחוֹר", "בַּיַּעַר", "חֲזָקָה", "גָּנוּב"]) ∧
    (presumedStolen true true = true ∧ presumedStolen false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    ((words.drop 17).take 2 = ["תִּיפְתָּר", "בְּשֶׁרָאוּהוּ"]) ∧
    (presumedStolen true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlackOxInTheForest
