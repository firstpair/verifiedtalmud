import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.KinshipReports
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:6:4–5.
MODELING: Judah and Simeon report the two schools differently. The two cases are mother-in-law and wife’s sister. Follow שלא פסל in the Hebrew of paragraph 5, where the English drops the negation. -/

def disqualifies (report : Person) (shammaiSchool mother : Prop) :=
  (report=«rabbi-yehudah-b-ilai» ∧ (mother ∨ shammaiSchool)) ∨ (report=«shimon-bar-yochai» ∧ mother ∧ shammaiSchool)

def attribution4 : List String := ["תַּנֵּי.", "אָמַר", "רִבִּי", "יוּדָה.", "מוֹדִין", "בֵּית", "שַׁמַּי", "וּבֵית", "הִלֵּל", "בְּבָא", "עַל", "חֲמוֹתוֹ", "שֶׁפָּסַל", "אֶת", "אִשְׁתּוֹ.", "וְעַל", "מַה", "נֶחְלְקוּ.", "בְּבָא", "עַל", "אֲחוֹת", "אִשְׁתּוֹ.", "שֶׁבֵּית", "שַׁמַּי", "אוֹמְרִים.", "פָּסַל.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "לֹא", "פָסַל.", "חֲבֵרַיָיא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "טַעֲמָא", "דְרִבִּי", "יוּדָה", "בָּאַשׁ", "יִשְׂרְפוּ", "אוֹתוֹ", "וְאֶתֶהֶן.", "מַה", "נָן", "קַיָימִין.", "אִם", "לְעִנְיָין", "שְׂרֵיפָה", "אֵין", "נִשְׂרֶפֶת", "אֶלָּא", "אַחַת.", "אֶלָּא", "אִם", "אֵינוֹ", "עִנְיָין", "לִשְׂרֵיפָה", "תְּנֵיהוּ", "עִנְיָין", "לְאִיסּוּר.", "עַד", "כְּדוֹן", "כְּרִבִּי", "עֲקִיבָה.", "כְּרִבִּי", "יִשְׁמָעֵאל.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "בָּאֵשׁ", "יִשְׂרְפוּ", "אוֹתוֹ", "וְאֶתְהֶן.", "הוּא", "וְאֶת", "שְׁנִיָיה.", "וְהָיוּ", "בֵית", "שַׁמַּי", "דָנִין.", "מַה", "בְמָקוֹם", "שֶׁבָּא", "אִיסּוּר", "הַקַּל", "עַל", "אִיסּוּרָה", "הַקַּלָּה", "אָסַר", "אֶת", "אוֹסְרָיו.", "כֵּיוָן", "שֶׁבָּא", "אִיסּוּר", "הֶחָמוּר", "עַל", "אִיסּוּרָה", "הַחֲמוּרָה", "אֵינוֹ", "דִין", "שֶׁנֶּאֱסוֹר", "אֶת", "אוֹסְרָיו.", "וְהֵיי", "דֵין", "אִיסּוּר", "קַל.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "רֹאשָׁה", "דְפִירְקָא.", "וְהָהֵן", "נוּקַל.", "אֵינוֹ", "אֶלָּא", "חוֹמֶר.", "שַׁנְיָיא", "הִיא", "שֶׁנִּישֵּׂאת", "לוֹ", "דֶרֶךְ", "הֵיתֵר."]
def attribution5 : List String := ["רִבִּי", "הוֹשַׁעְיָא", "רַבָּה", "אָמַר.", "בְּמַחֲזִיר", "אֶת", "גְּרוּשָׁתוֹ", "מִשֶּׁנִּישֵּׂאת", "הִיא", "מַתְנִיתָא.", "לָמָּה", "לִי", "מִשֶּׁנִּישֵּׂאת.", "אֲפִילוּ", "מִשְּׁנִּתְאָרְסָה.", "בְּגִין", "דְּרִבִּי", "יוֹסֵי", "בֶּן", "כִּיפֵּר.", "דְּרִבִּי", "יוֹסֵי", "בֶּן", "כִּיפֵּר", "אָמַר.", "מִן", "הָאֵירוּסִין", "מוּתֶּרֶת.", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר.", "בִּיבָמָה", "שֶׁנָּפְלָה", "לִפְנֵי", "שְׁנֵי", "יְבָמִין", "הִיא", "מַתְנִיתָא.", "עָשָׂה", "בָהּ", "אֶחָד", "מֵהֶן", "מַאֲמָר", "וְאַחַר", "כָּךְ", "בָּא", "עָלֶיהָ", "הַשֵּׁינִי.", "לָמָּה", "לִי", "עָשָׂה", "בָהּ", "מַאֲמָר.", "אֲפִילוּ", "לֹא", "עָשָׂה", "בָהּ", "מַאֲמָר.", "לָמָּה", "לִי", "בָּא", "עָלֶיהָ.", "אֲפִילוּ", "לֹא", "בָּא", "עָלֶיהָ.", "בְּגִין", "בֵּית", "שַׁמַּי.", "בְּגִין", "רִבִּי", "שִׁמְעוֹן.", "דְּתַנֵּי.", "אָמַר", "רִבִּי", "שִׁמְעוֹן.", "לֹא", "נֶחְלְקוּ", "בֵּית", "שַׁמַּי", "וּבֵית", "הִלֵּל", "בְּבָא", "עַל", "אֲחוֹת", "אִשְׁתּוֹ", "שֶׁלֹּא", "פָסַל", "אֶת", "אִשְׁתּוֹ.", "וְעַל", "מַה", "נֶחְלְקוּ.", "בְּבָא", "עַל", "חֲמוֹתוֹ.", "שֶׁבֵּית", "שַׁמַּי", "אוֹמְרִים.", "פָּסַל.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "לֹא", "פָסַל.", "וְהָיוּ", "בֵית", "הִלֵּל", "דָּנִין.", "הָאִישׁ", "מוּתָּר", "בְּכָל", "הַנָּשִׁים", "וְהָאִשָּׁה", "מוּתֶּרֶת", "בְּכָל", "הָאֲנָשִׁים.", "קִידְּשָׁהּ.", "[הוּא]", "אָסְרָהּ", "וְהִיא", "אֲסַרְתּוֹ.", "מְרוּבָּה", "אִיסּוּר", "שֶׁאָסְרָהּ", "מֵאִיסּוּר", "שִׁהִיא", "אֲסַרְתּוֹ.", "שֶׁהוּא", "אוֹסְרָהּ", "לֵילֵךְ", "לְהִינָּשֵׂא", "לְאִישׁ", "זָר.", "וְהִיא", "לֹא", "אָסְרָתוֹ", "אֶלָּא", "עַל", "קְרוֹבוֹתֶיהָ", "בִּלְבַד.", "וַהֲרֵי", "הַדְּבָרִים", "קַל", "וָחוֹמֶר.", "מַה", "אִם", "הִיא", "שֶׁאֲסוּרָה", "אִיסּוּר", "מְרוּבֶּה", "וְשָׁגְגָה", "עָלָיו", "בְּאִיסּוּרָהּ", "וְלֹא", "נֶאְסְרָה", "אֶלָּא", "לְמוּתָּר", "לָהּ.", "הוּא", "שֶׁאִיסּוּרוֹ", "אִיסּוּר", "מְמוּעָט", "וְשָׁגַג", "בְּאִיסּוּרוֹ", "אֵינוֹ", "דִין", "שֶׁלֹּא", "יְהֵא", "אָסוּר", "אֶלָּא", "לְמוּתָּר", "לוֹ.", "הָדֵין", "דִּין", "בְּשׁוֹגֵג.", "בְּמֵזִיד", "מְנַיִין.", "תַּלְמוּד", "לוֹמַר", "אוֹתָהּ.", "אוֹתָהּ", "שְׁכִיבָתָהּ", "אוֹסְרָתָהּ.", "אֵין", "שְׁכִיבַת", "אַחֶרֶת", "אוֹסְרָתָהּ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 32).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-akiva» then decide ((attribution4.drop 62).take 2 = ["כְּרִבִּי", "עֲקִיבָה."]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution4.drop 66).take 3 = ["תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל."]) else
  if p = «rebbi-hoshaia-the-father-of-the-mishnah» then decide ((attribution5.drop 0).take 3 = ["רִבִּי", "הוֹשַׁעְיָא", "רַבָּה"]) else
  if p = «rabbi-yose-b-kippar» then decide ((attribution5.drop 20).take 5 = ["דְּרִבִּי", "יוֹסֵי", "בֶּן", "כִּיפֵּר", "אָמַר."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution5.drop 28).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  false

theorem location (m : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rebbi-hoshaia-the-father-of-the-mishnah» = true ∧
     participant «rabbi-yose-b-kippar» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    ((disqualifies «rabbi-yehudah-b-ilai» True m ∧ ¬disqualifies «rabbi-yehudah-b-ilai» False m) ↔ ¬(disqualifies «shimon-bar-yochai» True m ∧ ¬disqualifies «shimon-bar-yochai» False m)) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold disqualifies
  grind

theorem stable (s m : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rebbi-hoshaia-the-father-of-the-mishnah» = true ∧
     participant «rabbi-yose-b-kippar» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    ((disqualifies «rabbi-yehudah-b-ilai» s m ↔ disqualifies «shimon-bar-yochai» s m) ↔ (s ↔ m)) := by
  refine ⟨by decide, ?_⟩
  have h : «rabbi-yehudah-b-ilai» ≠ «shimon-bar-yochai» := by decide
  unfold disqualifies
  grind

end Talmud.KinshipReports
