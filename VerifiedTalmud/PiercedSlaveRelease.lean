import VerifiedTalmud.Catalog
/-! 1:2:1. The flags say whether it is the Jubilee and whether the master died. Jubilee or the master’s death. -/
namespace Talmud.PiercedSlaveRelease
open Catalog

def words : List String := ["משנה:", "עֶבֶד", "עִבְרִי", "נִקְנֶה", "בְּכֶסֶף", "וּבִשְׁטָר", "וְקוֹנֶה", "אֶת", "עַצְמוֹ", "בַּשָׁנִים", "וּבַיּוֹבֵל", "וּבְגִרְעוֹן", "כֶּסֶף.", "יְתֵירָה", "עָלָיו", "אָמָה", "הָעִבְרִיָּה", "שֶׁקּוֹנָה", "אֶת", "עַצְמָהּ", "בַּסֵּימָנִים.", "הַנִּרְצָע", "נִקְנֶה", "בָרְצִיעָה", "וְקוֹנֶה", "אֶת", "עַצְמוֹ", "בַּיּוֹבֵל", "וּבְמִיתַת", "הָאָדוֹן."]

abbrev freed3467 (jubilee masterDied : Bool) : Bool := jubilee || masterDied

theorem textualCase  :
    ((words.drop 1).take 5 = ["עֶבֶד", "עִבְרִי", "נִקְנֶה", "בְּכֶסֶף", "וּבִשְׁטָר"]) ∧
    (freed3467 false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 9 = ["הַנִּרְצָע", "נִקְנֶה", "בָרְצִיעָה", "וְקוֹנֶה", "אֶת", "עַצְמוֹ", "בַּיּוֹבֵל", "וּבְמִיתַת", "הָאָדוֹן."]) ∧
    (freed3467 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiercedSlaveRelease
