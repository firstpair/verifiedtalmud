import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GofnaWeddingPairs
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 4:5:16.
MODELING: Rabbi Yohanan's eighty pairs of priestly brothers married to eighty pairs of sisters. Count two marriages per pair of sibling pairs and leave separately excluded categories unnumbered. -/

def account (p : Person) (pairs : Nat) (listed : Nat) (others : Nat) (total : Nat) := p=«rabbi-yochanan-b-napacha» ∧ pairs=80 ∧ listed=2*pairs ∧ total=listed+others

def attribution16 : List String := ["שְׁנֵי", "אֲרָזִים", "הָיוּ", "בְּהַר", "הַמִּשְׁחָה.", "בְּתַחַת", "אֶחָד", "מֵהֶן", "הָיוּ", "מוֹכְרִין", "אַרְבַּע", "חֲנוּיוֹת", "טַהֲרוֹת.", "וְהָאֶחָד", "הָיוּ", "מוֹצִיאין", "מִמֶּנּוּ", "אַרְבָּעִים", "סְאָה", "גוֹזָלוֹת", "בְּכָל", "חוֹדֶשׁ", "וָחוֹדֶשׁ.", "וּמֵהֶן", "הָיוּ", "מְסַפְּיקִין", "קִינִּים", "לְכָל", "יִשְׂרָאֵל.", "טוּר", "שִׁמְעוֹן", "הֲוָה", "מַפִּיק", "תַּלַת", "מְאָוְָון", "דְּגַרְבִּין", "דְּמַרְקוֹעַ", "לְקַיְיטָא", "כָּל", "עֲרוּבַת", "שׁוּבָּא.", "וְלָמָּה", "חָרַב.", "יֵשׁ", "אוֹמְרִים.", "מִפְּנֵי", "הַזְּנוּת.", "וְיֵשׁ", "אוֹמְרִין.", "שֶׁהָיוּ", "מְשַׂחֲקִין", "בַּכַּדּוּר.", "עֲשֶׂרֶת", "אֲלָפִים", "עֲיָירוֹת", "הָיוּ", "בְּהַר", "הַמֶּלֶךְ.", "וּלְרִבִּי", "אֶלְעָזָר", "בֶּן", "חַרְסוֹם", "אֶלֶף", "מִכּוּלָּם.", "וּכְנֶגִדָּן", "אֶלֶף", "סְפִינוֹת", "בַּיָּם.", "וְכוּלְּהֶם", "חָרְבוּ.", "שָׁלֹשׁ", "עֲיָירוֹת", "הָיָה", "קטמוס", "שֶׁלָּהֶן", "עוֹלֶה", "לִירוּשָׁלִַם", "בַּעֲגָלָה.", "כָּבוּל", "וְשִׁיחִין", "וּמִגְדַּל", "צְבָעְיָיא.", "וּשְׁלָשׁתָּן", "חָרְבוּ.", "כָּבוּל", "מִפְּנֵי", "הַמַּחְלוֹקֶת.", "שִׁיחִין", "מִפְּנֵי", "כְשָׁפִים.", "וּמִגְדַּל", "צְבָעְיָיא", "מִפְּנֵי", "הַזְּנוּת.", "שְׁלֹשָׁה", "כְפָרִים", "כָּל", "אֶחָד", "וְאֶחָד", "הָיָה", "מוֹצִיא", "כִפְלַיִים", "כְיוֹצְאֵי", "מִצרַיִם.", "כְּפַר", "בִּישׁ", "וּכְפַר", "שִׁיחְלַיָיא", "וּכְפַר", "דִּיכְרַיָיא.", "וְלָמָּה", "הוּא", "קְרִי", "לוֹן", "כְּפַר", "בִּישׁ.", "דְּלָא", "הֲווֹן", "מְקַבְּלִין", "לְעָבוֹרָאִ.", "וְלָמָּה", "הוּא", "קְרִי", "לוֹן", "כְּפַר", "שִׁיחְלַיָיא.", "דַּהֲווֹן", "מְרַבְּיָין", "בְּנֵיהוֹן", "כְּאִילֵּין", "תַּחְלוֹסַיָיא.", "וְלָמָּה", "הוּא", "קְרִי", "לוֹן", "כְּפַר", "דִּיכְרַיָיא.", "דַּהֲווֹן", "כָּל", "נְשֵׁיהוֹן", "יָלְדָן", "דִּיכְרִין.", "אִי", "לָא", "הֲוָות", "חָדָא", "מִינְּהוֹן", "נַפְקָא", "מִן", "תַּמָּן", "לָא", "הֲוָות", "יָלְדָה", "נוּקְבָּה.", "אַמַר", "רִבִּי", "יוֹחָנָן.", "שְׁמוֹנִים", "זוּגִים", "אַחִים", "כֹּהֲנִים", "נִישְּׂאוּ", "לִשְׁמוֹנִים", "זוּגוֹת", "אֲחָיוֹת", "כֹּהֲנוֹת", "בְּלַיְלָה", "אֶחָד", "בְּהָדָא", "גּוּפְנָא.", "חוץ", "מֵאַחִים", "בְּלֹא", "אֲחָיוֹת.", "מֵאֲחָיוֹת", "בְּלֹא", "אַחִים.", "חוּץ", "מִלְּוִיִּם.", "חוץ", "מִיִּשְׂרָאֵל.", "אַמַר", "רִבִּי", "יוֹחָנָן.", "שְׁמוֹנִים", "חֲנוּיוֹת", "שֶׁלְאוֹרְגֵי", "פַּלְגֵּס", "הָיוּ", "בְמִגְדַּל", "צְבָעְיָיא.", "אָמַר", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "שְׁמוֹנִים", "חֲנוּיוֹת", "שֶׁלְמוֹכְרֵי", "טַהֲרוֹת", "הָיוּ", "בִכְפַר", "אִימְרָא.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "חִיָיה", "בַּר", "בָּא.", "שֵׁמוֹנִים", "שִׁידּוֹת", "שֵׁלְמַתֶּכֶת", "הָיוּ", "בְשִׁיחִין.", "אָמַר", "רִבִּי", "יַנַּיי.", "שִׁידָּה", "לָא", "הָיְתָה", "בְיָמֵינוּ.", "רִבִּי", "זְעוּרָה", "בְשֵׁם", "רַב", "חוּנָא.", "אִימֵּר", "הִיא", "הָיְתָה", "קְטַנַּה", "שֶׁבַּמִּשְׁמָרוֹת.", "וְהִיא", "הָיִתָה", "מוֹצִיאָה", "שְׁמוֹנִים", "וַחֲמִשָּׁה", "אֶלֶף", "פִּירְחֵי", "כְהוּנָּה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-charsum» then decide ((attribution16.drop 58).take 4 = ["וּלְרִבִּי", "אֶלְעָזָר", "בֶּן", "חַרְסוֹם"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution16.drop 191).take 5 = ["אָמַר", "רִבִּי", "חִיָיה", "בַּר", "בָּא."]) else
  if p = «rabbi-yirmeyah» then decide ((attribution16.drop 203).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-yannai» then decide ((attribution16.drop 216).take 2 = ["רִבִּי", "יַנַּיי."]) else
  if p = «rav-zera» then decide ((attribution16.drop 222).take 2 = ["רִבִּי", "זְעוּרָה"]) else
  if p = «rav-huna» then decide ((attribution16.drop 224).take 3 = ["בְשֵׁם", "רַב", "חוּנָא."]) else
  if p = «watch-of-immer» then decide ((attribution16.drop 227).take 2 = ["אִימֵּר", "הִיא"]) else
  false

theorem minimumMarriages (pairs : Nat) (listed : Nat) (others : Nat) (total : Nat) : (participant «rabbi-elazar-b-charsum» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-huna» = true ∧
     participant «watch-of-immer» = true) ∧
    (account «rabbi-yochanan-b-napacha» pairs listed others total → 160≤total ∧ (total=160 ↔ others=0)) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

theorem recoveringTheRemainder (pairs : Nat) (listed : Nat) (others : Nat) (total : Nat) : (participant «rabbi-elazar-b-charsum» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-huna» = true ∧
     participant «watch-of-immer» = true) ∧
    (account «rabbi-yochanan-b-napacha» pairs listed others total → (total<2*listed ↔ others<160)) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

end Talmud.GofnaWeddingPairs
