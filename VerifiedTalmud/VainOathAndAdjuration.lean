import VerifiedTalmud.Catalog
/-! 3:10:1–2. The first flag marks a vain oath rather than an oath of expression; the second marks a deliberate oath, which is punished by lashes. The first flag marks one who was adjured by another; the second marks one who swore himself. The verse’s word “soul” links the oaths. -/
namespace Talmud.VainOathAndAdjuration
open Catalog

def paragraph1 : List String := ["משנה:", "שְׁבוּעַת", "בִּיטּוּי", "נוֹהֶגֶת", "בַּאֲנָשִׁים", "וּבַנָּשִׁים", "בָּרְחוֹקִים", "וּבַקְּרוֹבִים", "בַּכְּשֵׁרִים", "וּבַפְּסוּלִין", "בִּפְנֵי", "בֵית", "דִּין", "וְשֶׁלֹּא", "בִפְנֵי", "בֵית", "דִּין", "מִפִּי", "עַצְמוֹ.", "וְחַיָיבִין", "עַל", "זְדוֹנָהּ", "מַכּוֹת", "וְעַל", "שִׁגְגָתָהּ", "קָרְבָּן", "עוֹלֶה", "וְיוֹרֵד:", "שְׁבוּעַת", "שָׁוְא", "נוֹהֶגֶת", "בָּאֲנָשִׁים", "וּבַנָּשִׁים", "בָּרְחוֹקִים", "ובַקְּרוֹבִים", "בַּכְּשֵׁרִים", "וּבַפְּסוּלִים", "בִּפְנֵי", "בֵית", "דִּין", "וְשֶׁלֹּא", "בִפְנֵי", "בֵית", "דִּין", "וּמִפִּי", "עַצְמוֹ.", "וְחַיָיבִין", "עַל", "זְדוֹנָהּ", "מַכּוֹת", "וְעַל", "שִׁגְגָתָהּ", "פְּטוּרִין.", "אַחַת", "זוֹ", "וְאַחַת", "זוֹ", "הַמּוּשְׁבָּע", "מִפִּי", "אֲחֵרִים", "חַיָיב.", "כֵּיצַד", "(אָמַר)", "לֹא", "אָכַלְתִּי", "הַיּוֹם", "וְלֹא", "הִינַּחְתִּי", "תְפִילִּין", "הַיּוֹם.", "מַשְׁבִּיעֲךָ", "אֲנִי", "וְאָמַר", "אָמֵן.", "חַיָיב:"]
def paragraph2 : List String := ["הלכה:", "שְׁבוּעַת", "שָׁוְא", "כול׳.", "נֶפֶשׁ", "נֶפֶשׁ.", "מַה", "נֶפֶשׁ", "שֶׁנֶּאֱמַר", "בִּשְׁבוּעַת", "הָעֵדוּת", "עָשָׂה", "אֶת", "הַמּוּשְׁבָּע", "כְּנִשְׁבָּע.", "אַף", "שֶׁנֶּאֱמַר", "בִּשְׁבוּעַת", "הַפִּיקָדוֹן", "עָשָׂה", "הַמּוּשְׁבָּע", "כְּנִשְׁבָּע."]

def words : List String := paragraph1 ++ paragraph2
abbrev offering (vain intentional : Bool) : Bool := !vain && !intentional
abbrev bound (adjured swore : Bool) : Bool := adjured || swore

theorem textualCase (i : Bool) :
    ((words.drop 23).take 4 = ["וְעַל", "שִׁגְגָתָהּ", "קָרְבָּן", "עוֹלֶה"]) ∧
    (offering false i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s : Bool) :
    ((words.drop 86).take 3 = ["עָשָׂה", "אֶת", "הַמּוּשְׁבָּע"]) ∧
    (bound true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.VainOathAndAdjuration
