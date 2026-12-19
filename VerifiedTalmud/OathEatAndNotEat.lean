import VerifiedTalmud.Catalog
/-! 3:9:1. The flag says whether he ate; vain oath. Utterance oath. -/
namespace Talmud.OathEatAndNotEat
open Catalog

def words : List String := ["משנה:", "שְׁבוּעָה", "שֶׁאוֹכַל", "כִּכָּר", "זוֹ", "שְׁבוּעָה", "שֶׁלֹּא", "אוּכְלֶינָּה", "הָרִאשׁוֹנָה", "שְׁבוּעַת", "בִּיטּוּי", "וְהַשְּׁנִיָיה", "שְׁבוּעַת", "שָׁוְא.", "אֲכָלָהּ", "עָבַר", "עַל", "שְׁבוּעַת", "שָׁוְא.", "לֹא", "אֲכָלָהּ", "עָבַר", "עַל", "שְׁבוּעַת", "בִּיטּוּי:"]

abbrev vain4568 (ate : Bool) : Bool := ate

theorem textualCase  :
    ((words.drop 14).take 5 = ["אֲכָלָהּ", "עָבַר", "עַל", "שְׁבוּעַת", "שָׁוְא."]) ∧
    (vain4568 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 19).take 6 = ["לֹא", "אֲכָלָהּ", "עָבַר", "עַל", "שְׁבוּעַת", "בִּיטּוּי:"]) ∧
    (vain4568 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OathEatAndNotEat
