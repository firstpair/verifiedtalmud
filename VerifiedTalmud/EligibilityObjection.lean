import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EligibilityObjection
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 7:6:2.
MODELING: Yirmeyah objects to taking legal widowhood or divorce as necessary for return in every case. Model the stated widow counterexample without endorsing the later disputed attributions. -/

def eligibilityObjection (p : Person) (widow : Prop) (divorce : Prop) (returns : Prop) := p=«rabbi-yirmeyah» ∧ (returns ∧ ¬(widow ∨ divorce))

def attribution2 : List String := ["הלכה:", "הָעֶבֶד", "פּוֹסֵל", "מִשּׁוּם", "בִּיאָה", "כול׳.", "הָעֶבֶד", "מְנַיִין", "שֶׁבִּיאָתוֹ", "פוֹסֶלֶת.", "רִבִּי", "יוֹחָנָן", "אָמַר", "בְּשֶׁם", "רִבִּי", "יִשְׁמָעֵאל.", "וּבַת", "כֹּהֵן", "כִּי", "תִהְיֶה", "אַלְמָנָה", "וּגְרוּשָׁה", "וְזֶרַע", "אֵין", "לָהּ.", "שֶׁיֵּשׁ", "לָהּ", "עָלָיו", "אַלְמָנוּת", "וְגֵירוּשִׁין", "חוֹזֶרֶת.", "אֶת", "שֶׁאֵין", "לָהּ", "עָלָיו", "אַלְמָנוּת", "וְגֵירוּשִׁין", "אֵינָהּ", "חוֹזֶרֶת.", "הָתִיב", "רִבִּי", "יִרְמְיָה.", "הֲרֵי", "אַלְמָנָה", "שֶׁזִּינְתָה", "הֲרֵי", "אֵין", "לָהּ", "אַלְמָנוּת", "וְגֵירוּשִׁין", "וְחוֹזֶרֶת.", "רִבִּי", "יוֹסֵי", "לֹא", "אָמַר", "כֵּן", "אֶלָּא", "מִחְלְפָא", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוֹחָנָן.", "בְּגִיטִּין", "הוּא", "אָמַר.", "כּוּתִין", "מִשּׁוּם", "מַה", "הֵן", "פְּסוּלִין.", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יִשְׁמָעֵאל.", "מִשּׁוּם", "גּוֹי", "וְעֶבֶד", "הַבָּא", "עַל", "בַּת", "יִשְׂרָאֵל", "הַוְולָד", "מַמְזֵר.", "בְּקִידּוּשִׁין", "הוּא", "אָמַר.", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "תְּרֵיהוֹן", "אָמְרִין.", "הַוְולָד", "מַמְזֵר.", "הָכָא", "אָמַר", "לֵיהּ", "מִשּׁוּם", "גַּרְמֵיהּ", "וְהָכָא", "אָמַר", "לָהּ", "מִשּׁוּם", "רִבִּי", "יִשְׁמָעֵאל.", "שֶׁכֵּן", "לְדִבְרֵי", "חֲכָמִים", "הַוְולָד", "מַמְזֵר.", "רִבִּי", "חִזְקִיָּה", "לֹא", "אָמַר", "כֵּן", "אֶלָּא", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוֹחָנָָן.", "בְּגִיטִּין", "הוּא", "אָמַר.", "כּוּתִין", "מִשּׁוּם", "מַה", "הֵן", "פְּסוּלִין.", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יִשְׁמָעֵאל.", "מִשּׁוּם", "גּוֹי", "וְעֶבֶד", "הַבָּא", "עַל", "בַּת", "יִשְׂרָאֵל", "הַוְולָד", "מַמְזֵר.", "בְּקִידּוּשִׁין", "הוּא", "רִבִּי", "יוֹחָנָן", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "תְּרֵיהוֹן", "אָמְרִין.", "הַוְולָד", "מַמְזֵר.", "וְהָכָא", "הוּא", "אָמַר.", "אֶת", "שֶׁיֵּשׁ", "לוֹ", "עָלָיו", "אַלְמָנוּת", "וְגֵירוּשִׁין", "חוֹזֶרֶת", "וְאֶת", "שֶׁאֵין", "לָהּ", "עָלָיו", "אַלְמָנוּת", "וְגֵירוּשִׁין", "אֵינָהּ", "חוֹזֶרֶת.", "אָמַר", "רִבִּי", "מַתַּנְיָיה.", "סְלָקִית", "לִסְחוֹרָה", "וּשְׁמָעִית", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "יִשְׁמָעֵאל", "בְּנֵי", "יֵישׁוּעַ.", "וּבַת", "כֹּהֵן", "כִּי", "תִהְיֶה", "אַלְמָנָה", "וּגְרוּשָׁה", "וְזֶרַע", "אֵין", "לָהּ.", "אֶת", "שֶׁיֵּשׁ", "לָהּ", "עָלָיו", "אַלְמָנוּת", "וְגֵירוּשִׁין", "חוֹזֶרֶת.", "וְאֶת", "שֶׁאֵין", "לָהּ", "עָלָיו", "אַלְמָנוּת", "וְגֵירוּשִׁין", "אֵינָהּ", "חוֹזֶרֶת.", "וְאָמְרִת", "יֵאוּת.", "אֵין", "מַמְזֵר", "כְּרִבִּי", "יְהוֹשֻׁעַ.", "שֶׁאֵין", "מַמְזֵר", "אֶלָּא", "מֵאִשָּׁה", "שֶׁהִיא", "אֲסוּרָה", "עָלָיו", "אִיסּוּר", "עֶרְוָה", "וְחַיָיבִין", "עָלֶיהָ", "כָּרֵת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 10).take 4 = ["רִבִּי", "יוֹחָנָן", "אָמַר", "בְּשֶׁם"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution2.drop 14).take 3 = ["רִבִּי", "יִשְׁמָעֵאל.", "וּבַת"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution2.drop 88).take 4 = ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-hizkiyah» then decide ((attribution2.drop 112).take 3 = ["רִבִּי", "חִזְקִיָּה", "לֹא"]) else
  false

theorem criterion (widow : Prop) (divorce : Prop) (returns : Prop) (h : eligibilityObjection «rabbi-yirmeyah» widow divorce returns) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-hizkiyah» = true) ∧
    (¬(returns → widow ∨ divorce)) := by
  refine ⟨by decide, ?_⟩
  unfold eligibilityObjection at *
  grind

theorem consequence (widow : Prop) (returns : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-hizkiyah» = true) ∧
    (eligibilityObjection «rabbi-yirmeyah» widow False returns ↔ returns ∧ ¬widow) := by
  refine ⟨by decide, ?_⟩
  unfold eligibilityObjection at *
  grind

end Talmud.EligibilityObjection
