import VerifiedTalmud.Catalog
/-! 4:2:4. The prayer asks for a good heart, part, inclination, hope, name, eye and soul: seven. The first flag marks waking, the second that it is from sleep. In the house of Rebbi Yannai they say that one who wakes from sleep says it. -/
namespace Talmud.SevenGoodThingsOnWaking
open Catalog

def words : List String := ["דְּבֵית", "רִבִּי", "יַנַּאי", "אָמְרִין", "הַנּוֹעֵר", "מִשְּׁנָתוֹ", "צָרִיךְ", "לוֹמַר", "בָּרוּךְ", "אַתָּה", "יי", "מְחַיֵּה", "הַמֵּתִים.", "רִבּוֹנִי", "חָטָאתִי", "לָךְ", "יְהִי", "רָצוֹן", "מִלְּפָנֶיךָ", "יי", "אֱלֹהַי", "שֶׁתִּתֵּן", "לִי", "לֵב", "טוֹב", "חֵלֶק", "טוֹב", "יֵצֶר", "טוֹב", "סֵבֶר", "טוֹב", "שֵׁם", "טוֹב", "עַיִן", "טוֹבָה", "וְנֶפֶשׁ", "טוֹב", "וְנֶפֶשׁ", "שְׁפֵלָה", "וְרוּחַ", "נְמוּכָה.", "אַל", "יִתְחַלֵּל", "שִׁמְךָ", "בָנוּ", "וְאַל", "תַּעֲשֵׂינוּ", "שִׂיחָה", "בְּפִי", "כָל", "הַבִּרְיוֹת", "וְאַל", "תְּהִי", "אַחֲרִיתֵינוּ", "לְהַכְרִית", "וְלֹא", "תִקְוָותֵינוּ", "לְמַפַּח", "נֶפֶשׁ.", "וְאַל", "תַּצְרִיכֵינוּ", "לִידֵי", "מַתְּנוֹת", "בָּשָׂר", "וְדָם", "וְאַל", "תִּמְסוֹר", "מְזוֹנוֹתֵינוּ", "בִידֵי", "בָשָׂר", "וְדָם", "שֶׁמַּתְּנָתָם", "מְעוּטָה", "וְחֶרְפָּתָם", "מְרוּבָּה.", "וְתֵן", "חֶלְקֵינוּ", "בְתוֹרָתָךְ", "עִם", "עוֹשֵׂי", "רְצוֹנָךְ.", "בְּנֵה", "בֵיתָךְ", "הֵיכָלָךְ", "עִירָךְ", "וּמִקְדְּשָׁךְ", "בִּמְהֵרָה", "בְיָמֵינוּ."]

abbrev goods : List String := ["heart", "part", "inclination", "hope", "name", "eye", "soul"]
abbrev mustSay (awakes fromSleep : Bool) : Bool := awakes && fromSleep

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 0).take 3 = ["דְּבֵית", "רִבִּי", "יַנַּאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 23).take 12 = ["לֵב", "טוֹב", "חֵלֶק", "טוֹב", "יֵצֶר", "טוֹב", "סֵבֶר", "טוֹב", "שֵׁם", "טוֹב", "עַיִן", "טוֹבָה"]) ∧
    (goods.length = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 4).take 4 = ["הַנּוֹעֵר", "מִשְּׁנָתוֹ", "צָרִיךְ", "לוֹמַר"]) ∧
    (mustSay true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SevenGoodThingsOnWaking
