import VerifiedTalmud.Catalog
/-! 6:4:7. He tricked her; the flag says whether she is reputed betrothed. She is betrothed. -/
namespace Talmud.ReputedBetrothed
open Catalog

def words : List String := ["הַעֲרָמָה", "עָשָׂה.", "שְׁאִיל", "בדיומה", "וְאַיְיתִב", "לְאִמֵּיהּ", "בְגַוָוהּ.", "שְׁמַעַת", "וְקִיבְּלַת", "עָלֶיהָ.", "וְתַנִּינָן.", "יָצָא", "שְׁמָהּ", "בָּעִיר", "מְקוּדֶּשֶׁת", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת."]

abbrev betrothed2828 (reputation : Bool) : Bool := reputation

theorem textualCase  :
    ((words.drop 0).take 2 = ["הַעֲרָמָה", "עָשָׂה."]) ∧
    (betrothed2828 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 7 = ["יָצָא", "שְׁמָהּ", "בָּעִיר", "מְקוּדֶּשֶׁת", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת."]) ∧
    (betrothed2828 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ReputedBetrothed
