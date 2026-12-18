import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CalfExplanatoryVariables
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 3:4:7.
MODELING: Compare only the court category in the two explanations, the last report shared by Rav and Levi bar Sisi. Ritual means one of the three listed cultic acts. -/

def evidence (p : Person) (witnesses : Prop) (warned : Prop) := p=Person.eliezer ∧ witnesses ∧ warned

def conduct (p : Person) (ritual : Prop) := p=rav ∧ ritual

def attribution7 : List String := ["מַטְרוֹנָה", "שָׁאֲלָה", "אֶת", "רִבִּי", "לִעֶזֶר.", "מִפְּנֵי", "מַה", "חֵט", "אַחַת", "בְּמַעֲשֵׂה", "הָעֶגֶל", "וְהֵן", "מֵתִים", "בָּהּ", "שָׁלֹשׁ", "מִיתוֹת.", "אָמַר", "לָהּ.", "אֵין", "חָכְמָתָהּ", "שֶׁלָּאִשָּׁה", "אֶלָּא", "בְפִילְכָהּ.", "דִּכְתִיב", "וְכָל", "אִשָּׁה", "חַכְמַת", "לֵב", "בְּיָדֶיהָ", "טָווּ.", "אָמַר", "לוֹ", "הוּרְקִנוֹס", "בְּנוֹ.", "בִּשְׁבִיל", "שֶׁלֹּא", "לְהָשִׁיבָהּ", "דָּבָר", "אֶחָד", "מִן", "הַתּוֹרָה", "אִיבַּדְתָּ", "מִמֶּנִּי", "שְׁלֹשׁ", "מְאוֹת", "כּוֹר", "מַעֲשֵׂר", "בְּכָל", "שָׁנָה.", "אָמַר", "לֵיהּ.", "יִשְׂרְפוּ", "דִבְרֵי", "תוֹרָה", "וְאַל", "יִמְסְרוּ", "לְנָשִׁים.", "וּכְשֶׁיָּצְתָה", "אָמְרוּ", "לוֹ", "תַלְמִידָיו.", "רִבִּי.", "לְזוֹ", "דָחִיתָה", "בְקָנֶה.", "לָנוּ", "מַה", "אַתָּה", "מֵשִׁיב.", "רִבִּי", "בְּרֶכְיָה", "רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא", "בְשֵׁם", "רִבִּי", "לִיעֶזֶר.", "כָּל", "מִי", "שֶׁהָיָה", "לוֹ", "עֵדִים", "וְהַתְרָאָה", "הָיָה", "מֵת", "בְּבֵית", "דִּין.", "עֵדִים", "וְלֹא", "הַתְרָיָיה", "הָיָה", "נִבְדָק", "כְּסוֹטָה.", "לֹא", "עֵדִים", "וְלֹא", "הַתְרָיָיה", "הָיָה", "מֵת", "בַמַּגֵּפָה.", "רַב", "וְלֵוִי", "בַּר", "סִיסִי", "תְּרֵיהוֹן", "אָמְרִין.", "זִיבַּח", "קִיטֵּר", "נִיסַּךְ", "הָיָה", "מֵת", "בְּבֵית", "דִּין.", "טִיפַּח", "רִיקֵּד", "שִׂיחֵק", "הָיָה", "נִבְדָק", "כְּסוֹטָה.", "שָׂמַח", "בְּלִיבּוֹ", "הָיָה", "מֵת", "בַמַּגֵּפָה."]

def participant (p : Person) : Bool :=
  if p = «horkenos» then decide ((attribution7.drop 32).take 2 = ["הוּרְקִנוֹס", "בְּנוֹ."]) else
  if p = «rabbi-berekhyah» then decide ((attribution7.drop 69).take 2 = ["רִבִּי", "בְּרֶכְיָה"]) else
  if p = «rebbi-abba-b-kahana» then decide ((attribution7.drop 71).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא"]) else
  if p = «levi-b-sisi» then decide ((attribution7.drop 102).take 3 = ["וְלֵוִי", "בַּר", "סִיסִי"]) else
  false

theorem oppositePredictions (witnesses : Prop) (warned : Prop) (ritual : Prop) : (participant «horkenos» = true ∧
     participant «rabbi-berekhyah» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «levi-b-sisi» = true) ∧
    (evidence Person.eliezer witnesses warned ∧ ¬conduct rav ritual ↔ witnesses ∧ warned ∧ ¬ritual) := by
  refine ⟨by decide, ?_⟩
  unfold evidence conduct at *
  grind

theorem compatibilityPremise (witnesses : Prop) (warned : Prop) (ritual : Prop) : (participant «horkenos» = true ∧
     participant «rabbi-berekhyah» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «levi-b-sisi» = true) ∧
    ((evidence Person.eliezer witnesses warned ↔ conduct rav ritual) → (¬witnesses ∨ ¬warned) → ¬ritual) := by
  refine ⟨by decide, ?_⟩
  unfold evidence conduct at *
  grind

end Talmud.CalfExplanatoryVariables
