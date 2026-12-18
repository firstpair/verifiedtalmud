import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PriorTeruma
open Catalog
set_option autoImplicit false

def eat (p : Person) (e : Prop) := p=«rabbi-yochanan-b-napacha» ∨ p=«shmuel-(amora)» ∧ e

def attribution6 : List String := ["קָנָה", "וְלֹא", "חָלַק", "בֵּין", "בִּיאָה", "לְבִיאָה.", "מַה", "קָנָה.", "שְׁמוּאֵל", "אָמַר.", "לֹא", "קָנָה", "אֶלָּא", "בִּדְבָרִים", "הָאֲמוּרִים", "בַּפָּרָשָׁה.", "לִירַשׁ", "נִיכְסֵי", "הַמֵּת", "וּלְאָרְסָהּ", "לְאָחִיו", "וּלְהַתִּיר", "צָרָתָהּ", "לַשּׁוּק.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "קָנָה", "כָּל", "הַדְּבָרִים.", "אָמַר", "רִבִּי", "יִצְחָק", "בַּר", "אֶלְעָזָר.", "מַה", "פְלִיגִין.", "בְּשֶׁהֶעֱרָה", "בָהּ.", "אֲבָל", "אִם", "גָּמַר", "אֶת", "הַבִּיאָה", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁקָּנָה", "בְּכָל", "הַדְּבָרִים.", "אָמַר", "רִבִּי", "מַתַּנְיָיא.", "מַה", "פְלִיגִין.", "בְּבָא", "עָלֶיהָ", "עוֹדָהּ", "בְּבֵית", "אָבִיהָ.", "אֲבָל", "אִם", "בָּא", "עָלֶיהָ", "עוֹדָהּ", "בְּבֵית", "בַּעֲלָהּ", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁקָּנָה", "בְּכָל", "הַדְּבָרִים.", "אָמַר", "רִבִּי", "יוֹסֵי.", "מַתְנִיתָא", "אָמְרָה.", "כְּנָסָהּ", "הֲרֵי", "הִיא", "כְאִשְׁתּוֹ", "לְכָל", "דָּבָר."]
def attribution7 : List String := ["מַהוּ", "שֶׁתֹּאכַל", "בִּתְרוּמָה.", "רִבִּי", "בָּא", "בְשֵׁם", "שְׁמוּאֵל.", "נִרְאִין", "הַדְּבָרִים.", "אִם", "הָיְתָה", "אוֹכֶלֶת", "בִּתְרוּמָה", "בְחַיֵּי", "בַעֲלָהּ", "אוֹכֶלֶת.", "וְאִם", "לָאו", "אֵינָהּ", "אוֹכֶלֶת.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "אֲפִילוּ", "לֹא", "אָכְלָה", "אוֹכֶלֶת.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "אֲפִילוּ", "נִרְאֵית", "לֶאֱכוֹל.", "מַתְנִיתָא", "מְסַיְיעָא", "לְדֵין", "מַתְנִיתָא", "מְסַיְיעָא", "לְדֵין.", "מַתְנִיתָא", "מְסַיְיעָא", "לִשְׁמוּאֵל.", "בַּת", "יִשְׂרָאֵל", "פִּיקַּחַת", "שֶׁנִּישֵּׂאת", "לְכֹהֵן", "חֵרֵשׁ", "אֵינָהּ", "אוֹכֶלֶת", "בִּתְרוּמָה.", "מֵת", "וְנָפְלָה", "לִפְנֵי", "הַיָּבָם.", "אִם", "הָיָה", "פִּיקֵחַ", "אוֹכֶלֶת.", "חֵרֵשׁ", "אֵינָהּ", "אוֹכֶלֶת.", "מַתְנִיתָא", "מְסַיְיעָא", "לְרִבִּי", "יוֹחָנָן.", "בַּת", "יִשְׂרָאֵל", "פִּיקַּחַת", "שֶׁנִּתְאָרְסָה", "לְכֹהֵן", "פִּיקֵּחַ.", "לֹא", "הִסְפִּיק", "לְכוֹנְסָהּ", "לְחוּפָּה", "שֶׁלְּנִישּׂוּאִין", "עַד", "שֶׁיֶּחֱרַשׁ", "הוּא", "אוֹ", "עַד", "שֶׁנִּתְחָרְשָׁה", "הִיא", "אֵינָהּ", "אוֹכֶלֶת", "בִּתְרוּמָה.", "מֵת", "וְנָפְלָה", "לִפְנֵי", "הַיָּבָם", "אֲפִילוּ", "חֵרֵֵשׁ", "אוֹכֶלֶת.", "בְּזֶה", "יִיפֶּה", "כֹּחַ", "הַיָּבָם", "מִכּוֹחַ", "הַבַּעַל.", "שֶׁהַיָּבָם", "חֵרֵשׁ", "מַאֲכִיל", "וְהַבַּעַל", "חֵרֵשׁ", "אֵינוֹ", "מַאֲכִיל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-elazar» then decide ((attribution6.drop 31).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "אֶלְעָזָר."]) else
  if p = «rebbi-mattaniah» then decide ((attribution6.drop 51).take 2 = ["רִבִּי", "מַתַּנְיָיא."]) else
  if p = «rabbi-abba» then decide ((attribution7.drop 3).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution7.drop 27).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem gap (e : Prop) : (participant «rabbi-yitzhak-b-elazar» = true ∧
     participant «rebbi-mattaniah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (eat «rabbi-yochanan-b-napacha» e ∧ ¬eat «shmuel-(amora)» e ↔ ¬e) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  unfold eat at *
  grind

theorem infer (p : Person) (e : Prop) (h : eat p e) (a : ¬e) : (participant «rabbi-yitzhak-b-elazar» = true ∧
     participant «rebbi-mattaniah» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (p=«rabbi-yochanan-b-napacha» ∧ eat p True ∧ ¬eat «shmuel-(amora)» e) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «shmuel-(amora)» := by decide
  unfold eat at *
  grind

end Talmud.PriorTeruma
