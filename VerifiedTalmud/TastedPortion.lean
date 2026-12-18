import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.TastedPortion
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:1:12.
MODELING: Use the example with one olive of wine in a larger dish. Contrast Zeira's whole dish test and the combined-volume test in that example. -/

def whole (p : Person) (dish : Nat) (eaten : Nat) := p=«rav-zera» ∧ dish≤eaten

def combined (eaten : Nat) (olive : Nat) := olive≤eaten

def attribution12 : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כָּל", "נוֹתְנֵי", "טְעָמִים", "אֵין", "לוֹקִין", "עֲלֵיהֶן", "חוּץ", "מִנּוֹתְנֵי", "טְעָמִים", "שֶׁלְּנָזִיר.", "וְנָזִיר", "אֲפִילוּ", "לֹא", "טָעַם", "טַעַם", "מַמָּשׁוֹ", "שֶׁלְּאִיסּוּר.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל.", "כָּל", "נוֹתְנֵי", "טְעָמִים", "אֵין", "אִיסּוּר", "וְהֵיתֵר", "מִצְטָרְפִין.", "וְהַנָּזִיר", "אִיסּוּר", "וְהֵיתֵר", "מִצְטָרְפִין.", "מַתְנִיתָא", "מְסַיְיעָה", "לְדֵין", "וּמַתְנִיתָא", "מְסַיְיעָה", "לְדֵין.", "מַתְנִיתָא", "מְסַיְיעָה", "לְרִבִּי", "זְעִירָא.", "כְּזַיִת", "יַיִן", "שֶׁנָּפַל", "לִקְדֵירָה", "וְאָכַל", "מִמֶּנָּה", "כְּזַיִת", "פָּטוּר", "עַד", "שֶׁיֹּאכַל", "כּוּלָּהּ.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "בָּא", "בַּר", "מָמָל", "מִכֵּיוָן", "שֶׁאָכַל", "מִמֶּנָּה", "כְּזַיִת", "יְהֵא", "חַיָיב.", "מַתְנִיתָא", "מְסַיְיעָה", "לְרִבִּי", "בָּא", "בַּר", "מָמָל.", "מְמַשְׁמַע", "שֶׁנֶּאֱמַר", "וְכָל", "מִשְׁרַת", "עֲנָבִים", "לֹא", "יִשְׁתֶּה", "וַעֲנָבִים", "לַחִים", "וִיבֵישִׁים", "לֹא", "יֹאכֵל.", "וְכִי", "מָה", "הִנִּיחַ", "הַכָּתוּב", "שֶׁלֹּא", "אֲמָרוֹ.", "אָלָּא", "לְפִי", "שֶׁנֶּאֱמַר", "מִכֹּל", "אֲשֶׁר", "יֵעָשֶׂה", "מִגֶּפֶן", "הַיַּיִן", "מֵחַרְצָנִים", "וְעַד", "זָג", "לֹא", "יֹאכֵל.", "וּכְתִיב", "מִיַּיִן", "וְשֵׁכָר", "יַזִּיר.", "מַה", "תַּלְמוּד", "לוֹמַר", "וְכָל", "מִשְׁרַת", "עֲנָבִים", "לֹא", "יִשְׁתֶּה.", "אֶלָּא", "שֶׁאִם", "שָׁרָה", "עֲנָבִים", "בַּמַּיִם", "וְשָׁרָה", "פִיתּוֹ", "בָהֶן", "וְיֵשׁ", "בָּהֶן", "כְּדֵי", "לְצָרֵף", "כְּזַיִת", "חַיָיב.", "מִיכָּן", "אַתְּ", "דָן", "לְכָל", "הָאִיסּוּרִין", "שֶׁבַּתּוֹרָה.", "וּמָה", "הַיּוֹצֵא", "מִן", "הַגֶּפֶן", "שֶׁאֵין", "אִיסּוּרוֹ", "אִיסּוּר", "עוֹלָם", "וְאֵין", "אִיסּוּרוֹ", "אִיסּוּר", "הֲנָיָיה", "וְיֵשׁ", "לוֹ", "הֵיתֵר", "אַחַר", "אִיסּוּרוֹ", "עָשָׂה", "בוֹ", "טַעַם", "כְּעִיקָּר.", "שְׁאָר", "אִיסּוּרִין", "שֶׁבַּתּוֹרָה", "שֶׁאִיסּוּרָן", "אִיסּוּר", "עוֹלָם", "וְאִיסּוּרָן", "אִיסּוּר", "הֲנָיָיה", "וְאֵין", "לָהֶן", "הֵיתֵר", "אַחַר", "אִיסּוּרָן", "דִּין", "הוּא", "שֶׁנַּעֲשֶׂה", "בָהֶן", "טַעַם", "כְּעִיקָּר.", "מִיכָּן", "לָמְדוּ", "חֲכָמִים", "לְכָל", "נוֹתְנֵי", "טְעָמִים", "שֶׁהֵן", "אֲסוּרִין.", "וְקַשְׁיָא", "עַל", "דְּרִבִּי", "זְעִירָא.", "בְּכָל", "אָתָר", "אַתְּ", "אָמַר.", "עַד", "שֶׁיִּטְעוֹם", "וָכָא", "אַתְּ", "אָמַר.", "אֲפִילוּ", "לֹא", "טָעַם."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution12.drop 0).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution12.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((attribution12.drop 22).take 5 = ["אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל."]) else
  false

theorem gapBetweenMeasures (dish : Nat) (eaten : Nat) (olive : Nat) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-abba-b-rebbi-mamal» = true) ∧
    (combined eaten olive ∧ ¬whole «rav-zera» dish eaten ↔ olive≤eaten ∧ eaten<dish) := by
  refine ⟨by decide, ?_⟩
  unfold whole combined at *
  grind

theorem lastPartialServing (dish : Nat) (olive : Nat) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-abba-b-rebbi-mamal» = true) ∧
    (dish>0 → (combined (dish-1) olive ∧ ¬whole «rav-zera» dish (dish-1) ↔ olive<dish)) := by
  refine ⟨by decide, ?_⟩
  unfold whole combined at *
  grind

end Talmud.TastedPortion
