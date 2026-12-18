import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 12:3:3. Rabbi asks for continuity of those who attended him in life.
MODEL: Treat the request as retaining each attendant with no restriction on additional helpers. Individuals are indexed by natural numbers.
-/
namespace Talmud.ServiceContinuity
open Catalog

def test (v : Person) (life later : Nat → Prop) := v=«rabi» ∧ ∀ i, life i → later i

def attribution3 : List String := ["רִבִּי", "צִיוָה", "שְׁלֹשָׁה", "דְבָרִים", "בִּשְׁעַת", "פְּטִירָתוֹ.", "אַל", "תָּזוּז", "אַלְמָנָתִי", "מִבֵּיתִי.", "וְאַל", "תַּסְפִּידוּנִי", "בָּעֲיָירוֹת.", "וּמִי", "שֶׁנִּיטְפַּל", "בִּי", "בְּחַיָּי", "יְטַפֵּל", "בִּי", "בְמוֹתִי.", "אַל", "תָּזוּז", "אַלְמָנָתִי", "מִבֵּיתִי.", "וְלֹא", "מַתְנִיתָא", "הִיא.", "אַלְמָנָה", "שֶׁאָמְרָה.", "אֵי", "אֶפְשִׁי", "לָזוּז", "מִבֵּית", "בַּעֲלִי.", "אָמַר", "רִבִּי", "דּוֹסָא.", "דְּלָא", "יֵימְרוּן", "לָהּ.", "בֵּייתָא", "דִּנְשִׂוָותָא", "הוּא", "מִשְׁתַּעְבֵּד", "לִנְשִׂוָותָא.", "אָמַר", "רִבִּי", "לָעְזָר", "בֶּן", "יוֹסֵי.", "כְּהָדָא", "דְתַנֵּי.", "דָּרָה", "בַבַּיִת", "כְּשֵׁם", "שֶׁהָיְתָה", "דָּרָה", "וּבַעֲלָהּ", "נָתוּן", "בִּמְדִינַת", "הַיָּם.", "וּמִשְׁתַּמֵּשׁ", "בִּכְלֵי", "כֶסֶף", "וּבִכְלֵי", "זָהָב", "כְּשֵׁם", "שֶׁהָיְתָה", "מִשְׁתַּמֶּשֶׁת", "וּבַעֲלָהּ", "נָתוּן", "בִּמְדִינַת", "הַיָּם.", "וְנִיזּוֹנֶת", "כְּשֵׁם", "שֶׁהָיְתָה", "נִיזּוֹנֶת", "וּבַעֲלָהּ", "נָתוּן", "בִּמְדִינַת", "הַיָּם.", "וְאַל", "תַּסְפִּידוּנִי", "בָּעֲיָירוֹת.", "מִפְּנֵי", "הַמַּחֲלוֹקֶת.", "וּמִי", "שֶׁנִּיטְפַּל", "בִּי", "בְּחַיָּי", "יְטַפֵּל", "בִּי", "בְמוֹתִי.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "דְּצִיפּוֹרִין.", "כְּגוֹן", "יוֹסֵף", "אֶפְרָתִי.", "יוֹסֵה", "חֵפָנִי.", "רִבִּי", "חִזְקִיָּה", "מוֹסִיף.", "אַל", "תַּרְבּוּ", "עָלַי", "תַּכְרִיכִין.", "וּתְהֵא", "אֲרוֹנִי", "נְקוּבָה", "לָאָרֶץ.", "מִילְתָא", "אָמְרָה", "בְּסַדִּין", "אֶחָד", "הוּא", "נִקְבַּר", "רִבִּי.", "דְּרִבִּי", "אָמַר.", "כְּמַה", "דְּבַר", "נַשָּׁא", "אֲזִיל", "הוּא", "אֲתִי.", "וְרַבָּנִין", "אָמְרִין.", "כְּמוֹ", "דְבַר", "נָשׁ", "אֲזִיל", "הוּא", "אֲתִי.", "תַּנֵּי", "בְשֵׁם", "רִבִּי", "נָתָן.", "כְּסוּת", "הַיּוֹרֶדֶת", "עִם", "אָדָם", "לִשְׁאוֹל", "הִיא", "בָאָה", "עִמּוֹ.", "מַאי", "טַעֲמָא.", "תִּתְהַפֵּךְ", "כְּחוֹמֶר", "חוֹתָם", "וְיִתְיַצְּבוּ", "כְּמוֹ", "לְבוּשׁ.", "אַנְטוֹלִינוֹס", "שְׁאַל", "לְרִבִּי.", "מַהוּ", "הָדֵין", "דִּכְתִיב", "תִּתְהַפֵּךְ", "כְּחוּמֶר", "חוֹתָם.", "אָמַר", "לֵיהּ.", "מִי", "שֶׁהוּא", "מֵבִיא", "אֶת", "הַדּוֹר", "הוּא", "מַלְבִּישׁוֹ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-dosa» then decide ((attribution3.drop 35).take 2 = ["רִבִּי", "דּוֹסָא."]) else
  if p = «rabbi-elazar-b-yose» then decide ((attribution3.drop 46).take 4 = ["רִבִּי", "לָעְזָר", "בֶּן", "יוֹסֵי."]) else
  if p = «rebbi-hanina-of-sepphoris» then decide ((attribution3.drop 94).take 3 = ["רִבִּי", "חֲנַנְיָה", "דְּצִיפּוֹרִין."]) else
  if p = «yose-ephrati» then decide ((attribution3.drop 98).take 2 = ["יוֹסֵף", "אֶפְרָתִי."]) else
  if p = «yosef-hefni» then decide ((attribution3.drop 100).take 2 = ["יוֹסֵה", "חֵפָנִי."]) else
  if p = «rabbi-hizkiyah» then decide ((attribution3.drop 102).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «rabbi-natan-habavli» then decide ((attribution3.drop 138).take 2 = ["רִבִּי", "נָתָן."]) else
  if p = «book-of-job» then decide ((attribution3.drop 150).take 4 = ["תִּתְהַפֵּךְ", "כְּחוֹמֶר", "חוֹתָם", "וְיִתְיַצְּבוּ"]) else
  if p = «antoninus1» then decide ((attribution3.drop 156).take 1 = ["אַנְטוֹלִינוֹס"]) else
  false

theorem criterion (a b c : Nat → Prop) (_h : test «rabi» a b) (_k : test «rabi» b c) :
    (participant «rabbi-dosa» = true ∧
     participant «rabbi-elazar-b-yose» = true ∧
     participant «rebbi-hanina-of-sepphoris» = true ∧
     participant «yose-ephrati» = true ∧
     participant «yosef-hefni» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-natan-habavli» = true ∧
     participant «book-of-job» = true ∧
     participant «antoninus1» = true) ∧
    (test «rabi» a c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (a b : Nat → Prop) (_h : test «rabi» a b) (i : Nat) :
    (participant «rabbi-dosa» = true ∧
     participant «rabbi-elazar-b-yose» = true ∧
     participant «rebbi-hanina-of-sepphoris» = true ∧
     participant «yose-ephrati» = true ∧
     participant «yosef-hefni» = true ∧
     participant «rabbi-hizkiyah» = true ∧
     participant «rabbi-natan-habavli» = true ∧
     participant «book-of-job» = true ∧
     participant «antoninus1» = true) ∧
    (test «rabi» a (fun j => b j ∧ j≠i) ↔ ¬a i) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ServiceContinuity
