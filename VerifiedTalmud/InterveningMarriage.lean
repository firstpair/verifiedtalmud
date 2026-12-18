import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.InterveningMarriage
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 14:1:4.
MODELING: Use Hiyya's four combinations after actual divorce and remarriage. Hold other barriers fixed. Returned denotes lawful return to the first husband. No analogy to the subsequent report of mistaken death is assumed. -/

def cases (p : Person) (firstHearing : Prop) (secondHearing : Prop) (remarried : Prop) (returned : Prop) := p=«rabbi-chiyya» ∧ ((firstHearing ∧ secondHearing ∧ remarried → ¬returned) ∧ (firstHearing ∧ ¬secondHearing ∧ remarried → ¬returned) ∧ (¬firstHearing ∧ secondHearing ∧ remarried → ¬returned) ∧ (¬firstHearing ∧ ¬secondHearing ∧ remarried → ¬returned))

def attribution4 : List String := ["רִבִּי", "לָעְזָר", "שָׁאַל", "לְרִבִּי", "יוֹחָנָן.", "אִשְׁתּוֹ", "שֶׁלַּחֵרֵשׁ", "וְשֶׁלַּשּׁוֹטֶה.", "אָמַר", "לֵיהּ.", "אֲפִילוּ", "אָשָׁם", "תָּלוּי", "אֵין", "בָּהּ.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יוּחָנָן", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר.", "אֲפִילוּ", "אָשָׁם", "תָּלוּי", "אֵין", "בָּהּ.", "מִכֵּיוָן", "דְּאַתְּ", "אָמַר.", "אֲפִילוּ", "אָשָׁם", "תָּלוּי", "אֵין", "בָּהּ", "וּבָא", "אַחֵר", "וְקִידְּשָׁהּ", "נִתְפְּשׂוּ", "בָהּ", "קִידּוּשִׁין.", "גֵּירַשׁ", "מוּתֶּרֶת", "לְהִינָּשֵׂא", "לָרִאשׁוֹן.", "הָדָא", "הִיא", "דְתַנֵּי", "רִבִּי", "חִיָיה.", "אִשְׁתּוֹ", "שֶׁלַּחֵרֵשׁ", "שֶׁגֵּירְשָׁהּ", "חֵרֵשׁ", "וְהָלְכָה", "וְנִישֵּׂאת", "לְחֵרֵשׁ", "אוֹ", "לְפִקֵּחַ.", "קוֹרֵא", "אֲנִי", "עָלֶיהָ", "לֹא", "יוֹכַל", "בַּעֲלָהּ", "הָרִאשׁוֹן", "אֲשֶׁר", "שִׁלְּחָהּ", "לָשׁוּב", "לְקַחְתָּהּ.", "אִשְׁתּוֹ", "שֶׁלַּפִּיקֵחַ", "שֶׁגֵּירְשָׁהּ", "וְהָלְכָה", "וְנִישֵּׂאת", "לְחֵרֵשׁ", "אוֹ", "לְפִיקֵּחַ.", "קוֹרֵא", "אֲנִי", "עָלֶיהָ", "לֹא", "יוֹכַל", "בַּעֲלָהּ", "הָרִאשׁוֹן", "אֲשֶׁר", "שִׁלְּחָהּ.", "אִשְׁתּוֹ", "שֶׁלַּחֵרֵשׁ", "שֶׁהָלַךְ", "לוֹ", "בַעֲלָהּ", "לִמְדִינַת", "הַיָּם.", "וּבָאוּ", "וְאָמְרוּ", "לָהּ.", "מֵת", "בַּעֲלֵיךְ.", "וְהָלְכָה", "וְנִישֵּׂאת", "לְחֵרֵשׁ", "אוֹ", "לְפִיקֵּחַ", "וְאַחַר", "כָּךְ", "בָּא", "בַעֲלָהּ.", "תֵּצֵא", "מִזֶּה", "וּמִזֶּה.", "אִשְׁתּוֹ", "שְׁלַּפִּיקֵחַ", "שֶׁהָלַךְ", "בַעֲלָהּ", "לִמְדִינַת", "הַיָּם.", "בָּאוּ", "וְאָמְרוּ", "לָהּ.", "מֵת", "בַּעֲלֵיךְ.", "וְהָלְכָה", "וְנִישֵּׂאת", "לְחֵרֵשׁ", "וְאַחַר", "כָּךְ", "בָּא", "הַפִּיקֵּחַ.", "הֲוֵינָן", "סָבְרִין", "מֵימַר.", "יוֹצִיא", "הַחֵרֵשׁ", "וִיקַיֵים", "הַפִּיקֵּחַ.", "עוֹד", "הִיא", "כְאִילֵּין", "קְנָסַיָיא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution4.drop 0).take 3 = ["רִבִּי", "לָעְזָר", "שָׁאַל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 3).take 2 = ["לְרִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution4.drop 15).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution4.drop 22).take 2 = ["רִבִּי", "הִילָא"]) else
  false

theorem uniformRestriction (firstHearing : Prop) (secondHearing : Prop) (remarried : Prop) (returned : Prop) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    (cases «rabbi-chiyya» firstHearing secondHearing remarried returned ↔ (remarried → ¬returned)) := by
  refine ⟨by decide, ?_⟩
  unfold cases at *
  grind

theorem whyMixedCasesMatter (firstHearing : Prop) (secondHearing : Prop) (remarried : Prop) (returned : Prop) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    ((((firstHearing ↔ secondHearing) ∧ remarried → ¬returned) ∧ ¬cases «rabbi-chiyya» firstHearing secondHearing remarried returned) ↔ remarried ∧ returned ∧ ¬(firstHearing ↔ secondHearing)) := by
  refine ⟨by decide, ?_⟩
  unfold cases at *
  grind

end Talmud.InterveningMarriage
