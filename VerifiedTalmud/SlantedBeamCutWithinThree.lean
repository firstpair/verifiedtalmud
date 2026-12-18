import VerifiedTalmud.Catalog
/-! 1:3:5. The flag says whether it would be seen below twenty cubits. Forbidden. -/
namespace Talmud.SlantedBeamCutWithinThree
open Catalog

def words : List String := ["קוֹרָה", "שֶׁרֹאשָׁהּ", "אֶחָד", "לְמַעֲלָה", "מֵעֶשְׂרִים", "אַמָּה", "וְרֹאשָׁהּ", "אֶחָד", "לְמַטָָּה", "מֵעֶשְׂרִים", "אַמָּה.", "רוֹאִין", "שֶׁאִילּוּ", "יָגוּד", "בְּתוֹךְ", "שְׁלֹשָׁה", "טְפָחִים", "וְהִיא", "נִרָאֵית", "בְּתוֹךְ", "עֶשְׂרִים", "אַמָּה", "מוּתָּר.", "וְאִם", "לָאו", "אָסוּר.", "קוֹרָה", "שֶׁרֹאשָׁהּ", "אֶחָד", "לְמַעֲלָה", "מֵעֲשָׂרִהָ", "טְפָחִים", "וְרֹאשָׁהּ", "אֶחָד", "לְמַטָּה", "מֵעֲשָׂרִהָ", "טְפָחִים.", "רוֹאִין", "שֶׁאִילּוּ", "יָגוּד", "בְּתוֹךְ", "שְׁלֹשָׁה", "וְהִיא", "נִרָאֵית", "בְּתוֹךְ", "עֲשָׂרִהָ", "טְפָחִים", "מוּתָּר.", "וְאִם", "לָאו", "אָסוּר."]

abbrev permitted3135 (seenBelow : Bool) : Bool := seenBelow

theorem textualCase  :
    ((words.drop 11).take 12 = ["רוֹאִין", "שֶׁאִילּוּ", "יָגוּד", "בְּתוֹךְ", "שְׁלֹשָׁה", "טְפָחִים", "וְהִיא", "נִרָאֵית", "בְּתוֹךְ", "עֶשְׂרִים", "אַמָּה", "מוּתָּר."]) ∧
    (permitted3135 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 3 = ["וְאִם", "לָאו", "אָסוּר."]) ∧
    (permitted3135 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlantedBeamCutWithinThree
