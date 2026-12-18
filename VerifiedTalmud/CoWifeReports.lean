import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CoWifeReports
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:1:12.
MODELING: Compare Zeira's two co-wife cases with the general exception transmitted in the name of Rabbi Yohanan. Suspected and divorced characterize the other wife. Consider disjoint categories in comparing the reports. -/

def pair (p : Person) (suspected : Prop) (divorced : Prop) (permitted : Prop) := p=«rav-zera» ∧ (suspected → ¬permitted) ∧ (divorced → permitted)

def allExcept (p : Person) (suspected : Prop) (permitted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (permitted ↔ ¬suspected)

def attribution12 : List String := ["סוֹטָה", "כְּשֵׁם", "שֶׁהִיא", "אֲסוּרָה", "לַבַּעַל", "כָּךְ", "הִיא", "אֲסוּרָה", "לַבּוֹעֵל.", "כְּשֵׁם", "שֶׁהִיא", "אֲסוּרָה", "לְאָחִיו", "שֶׁלַּבַּעַל", "כָּךְ", "הִיא", "אֲסוּרָה", "לְאָחִיו", "שֶׁלַּבּוֹעֵל.", "יָכוֹל", "כְּשֵׁם", "שֶׁצָּרַת", "סוֹטָה", "אֲסוּרָה", "לְאָחִיו", "שֶׁלַּבַּעַל", "כָּךְ", "תְּהֵא", "אֲסוּרָה", "לְאָחִיו", "שֶׁלַּבּוֹעֵל.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "הָאִשָּׁה", "שֶׁהָלַךְ", "בַּעֲלָהּ", "לִמְדִינַת", "הַיָּם.", "בָּאוּ", "וְאָמְרוּ", "לָהּ.", "מֵת", "בַּעֲלֵיךְ.", "וְהָיָה", "לָהּ", "יָבָם", "כָּאן", "וְיִבְּמָהּ", "וָמֵת.", "וְאַחַר", "כָּךְ", "בָּא", "בַּעֲלָהּ.", "אָסוּר", "בָּהּ", "וּמוּתָּר", "בְּצָרָתָהּ.", "אָסוּר", "בָהּ", "וּמוּתָּר", "בְּאֵשֶׁת", "אָחִיו.", "וְאֵשֶׁת", "אָחִיו", "לֹא", "כְצָרַת", "סוֹטָה", "הִיא.", "הָדָא", "אָמְרָה", "שֶׁצָּרַת", "סוֹטָה", "מוּתָּר", "לְאָחִיו", "שֶׁלַּבּוֹעֵל.", "אָמַר", "רִבִּי", "יוּדָן.", "אַתְיָיא", "כְרַבָּנִן", "דְּתַמָּן.", "דְּאָמַר", "רִבִּי", "הִילָא", "וְתַנֵּיי", "תַמָּן.", "כָּל", "הַעֲרָיוֹת", "אֵינָן", "צְרִיכוֹת", "מִמֶּנּוּ", "גֵט", "חוּץ", "מֵאֵשֶׁת", "אִישׁ", "בִּלְבָד.", "רִבִּי", "עֲקִיבָה", "אוֹמֵר.", "אַף", "אֲחוֹת", "אִשְׁתּוֹ", "וְאֵשֶׁת", "אָחִיו", "(לֹא", "כְצָרַת", "סוֹטָה", "הִיא.", "הָדָא", "אָמְרָה.", "צָרַת", "סוֹטָה", "מוּתֶּרֶת", "לְאָחִיו", "שֶׁל", "בּוֹעֵל.)", "בְּרַם", "כְּרַבָּנִן", "דְּהָכָא.", "רִבִּי", "חִיָיה", "אָמַר", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "הַכֹּל", "מוֹדִין", "בְּאֵשֶׁת", "אָחִיו", "שֶׁהִיא", "צְרִיכָה", "הִימֶּינּוּ", "גֵט", "מִשּׁוּם", "הֲלָכָה", "אֵשֶׁת", "אִישׁ", "קָנָה", "בָהּ.", "עֶרְוָה", "[הִיא].", "וְעֶרְוָה", "פּוֹטֶרֶת", "צָרָתָהּ.", "אָמַר", "רִבִּי", "חֲנַנְיָה.", "אֲפִילוּ", "כְרַבָנִן", "דְּהָכָא", "אַתְיָיא", "הִיא.", "בָּהּ", "קָנְסוּ", "וְלֹא", "קָנְסוּ", "בְיוֹרְשֶׁיהָ.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "בְּרֵיהּ", "דְּרִבִּי", "הִילֵּל.", "אִם", "כְּרַבָּנִן", "דְּתַמָּן", "יְהֵא", "מוּתָּר", "בָּהּ.", "רִבִּי", "זְעִירָה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "צָרַת", "סוֹטָה", "אֲסוּרָה", "וְצָרַת", "גְּרוּשָׁה", "מוּתֶּרֶת.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כָּל", "הַצָּרוֹת", "מוּתָּרוֹת", "חוּץ", "מִצָּרַת", "סוֹטָה.", "שְׁמוּאֵל", "אָמַר.", "גְּרוּשָׁה", "עַצְמָהּ", "מוּתֶּרֶת", "לְבֵיתָהּ.", "מַה", "פְלִיג.", "בְּגִין", "דַּהֲווֹן", "עָסְקִין", "בְּצָרוֹת", "לֹא", "אִדְכָּרִין", "גְּרוּשׁוֹת.", "צָרַת", "סוֹטָה", "לָמָּה", "הִיא", "אֲסוּרָה.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "מֵרֵיח", "עֶרְוָה", "נָגְעוּ", "בָהּ.", "רַב", "אָמַר.", "מִפְּנֵי", "שֶׁכָּתוּב", "בָּהּ", "טוּמְאָה", "כַעֲרָיוֹת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((attribution12.drop 77).take 2 = ["רִבִּי", "יוּדָן."]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution12.drop 83).take 2 = ["רִבִּי", "הִילָא"]) else
  if p = «rabbi-akiva» then decide ((attribution12.drop 97).take 2 = ["רִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-chiyya» then decide ((attribution12.drop 120).take 2 = ["רִבִּי", "חִיָיה"]) else
  if p = «hanania-cowife-report» then decide ((attribution12.drop 146).take 2 = ["רִבִּי", "חֲנַנְיָה."]) else
  if p = «rebbi-hananiah-b-rebbi-hillel» then decide ((attribution12.drop 159).take 5 = ["רִבִּי", "חֲנַנְיָה", "בְּרֵיהּ", "דְּרִבִּי", "הִילֵּל."]) else
  if p = «rebbi-hillel» then decide ((attribution12.drop 162).take 2 = ["דְּרִבִּי", "הִילֵּל."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution12.drop 181).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «shmuel-(amora)» then decide ((attribution12.drop 194).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  if p = «rav» then decide ((attribution12.drop 221).take 2 = ["רַב", "אָמַר."]) else
  false

theorem coverageOfCases (suspected : Prop) (divorced : Prop) (permitted : Prop) : (participant «rabbi-yudan» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «hanania-cowife-report» = true ∧
     participant «rebbi-hananiah-b-rebbi-hillel» = true ∧
     participant «rebbi-hillel» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav» = true) ∧
    (¬(suspected ↔ divorced) → (pair «rav-zera» suspected divorced permitted ↔ allExcept «rabbi-yochanan-b-napacha» suspected permitted)) := by
  refine ⟨by decide, ?_⟩
  unfold pair allExcept at *
  grind

theorem addedReach (suspected : Prop) (divorced : Prop) (permitted : Prop) : (participant «rabbi-yudan» = true ∧
     participant «rabbi-ila-jerusalem» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «hanania-cowife-report» = true ∧
     participant «rebbi-hananiah-b-rebbi-hillel» = true ∧
     participant «rebbi-hillel» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rav» = true) ∧
    (pair «rav-zera» suspected divorced permitted ∧ ¬allExcept «rabbi-yochanan-b-napacha» suspected permitted ↔ ¬suspected ∧ ¬divorced ∧ ¬permitted) := by
  refine ⟨by decide, ?_⟩
  unfold pair allExcept at *
  grind

end Talmud.CoWifeReports
