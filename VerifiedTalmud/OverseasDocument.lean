import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OverseasDocument
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:1:2.
MODELING: Test the objection to Shmuel's possible overseas divorce explanation in the betrothal case. Allow the suggested exception provisionally without resolving the later priesthood objection. -/

def hypothesis (p : Person) (possible : Prop) (exception : Prop) (returnAllowed : Prop) (betrothal : Prop) := p=«shmuel-(amora)» ∧ possible ∧ (betrothal ∧ ¬exception → ¬returnAllowed)

def attribution2 : List String := ["הלכה:", "הָאִשָּׁה", "שֶׁהָלַךְ", "בַּעֲלָהּ", "לִמְדִינַת", "הַיָּם", "כול׳.", "כְּמַה", "דְתֵימַר", "תַּמָּן", "מַפְרִישִׁין", "אוֹתָן", "שְׁלֹשָׁה", "חֳדָשִׁים", "שֶׁמָּא", "מְעוֹבָּרוֹת", "הֵן.", "וְאִם", "הָיוּ", "קְטַנּוֹת", "וְלֹא", "הָיוּ", "רְאוּיוֹת", "לְוְולָד", "מַחֲזִירִין", "אוֹתָן", "מִיָּד.", "וְאָמַר", "אַף", "הָכָא", "כֵן.", "שַׁנְיָיא", "הִיא", "תַמָּן", "שֶׁאֲחֵרִים", "הִטְעוּ", "בָהֶן.", "וְהָכָא", "לֹא", "אֲחֵרִים", "הִטְעוּ", "בָהּ.", "קְנָס", "קָנְסוּ", "בָהּ", "שֶׁתְּהֵא", "בוֹדֶקֶת", "יָפֶה.", "וְיִקְנְסוּ", "בָה", "אֶצֶל", "הַשֵּׁינִי", "וְלֹא", "יִקְנְסוּ", "בָה", "אֶצֶל", "הָרִאשׁוֹן.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "מֵרֵיחַ", "עֶרְוָה", "נָגְעוּ", "בָהּ.", "מֵעַתָּה", "לֹא", "תְהֵא", "צְרִיכָה", "מִמֶּנּוּ", "גֵט.", "שַׁנְיָיא", "הִיא", "שֶׁנִּישֵּׂאת", "לוֹ", "דֶרֶךְ", "הֵיתֵר.", "שְׁמוּאֵל", "אָמַר.", "אוֹמֵר", "אֲנִי.", "שֶׁמָּא", "שִׁילַּח", "לָהּ", "גִיטָּהּ", "מִמְּדִינַת", "הַיָּם.", "הָתִיב", "רִבִּי", "חַגַּיי", "קוֹמֵי", "רִבִּי", "זְעִירָה.", "וְהָתַנִּינָן.", "אָמְרוּ", "לָהּ.", "מֵת", "בַּעֲלֵיךְ.", "וְנִתְקַדְּשָׁה", "וְאַחַר", "כָּךְ", "בָּא", "[בַעֲלָהּ].", "מוּתֶּרֶת", "לַחֲזוֹר", "לוֹ.", "אִם", "אוֹמֵר", "אַתְּ.", "שֶׁמָּא", "שִׁילַּח", "לָהּ", "גִיטָּהּ", "מִמְּדִינַת", "הַיָּם.", "תְּהֵא", "אֲסוּרָה", "לַחֲזוֹר", "לוֹ.", "אֶלָּא", "כְרִבִּי", "יוֹסֵי", "בֶן", "כִּיפֵּר.", "דְּרִבִּי", "יוֹסֵי", "בֶן", "כִּיפֵּר", "אָמַר.", "מִן", "הָאֵירוּסִין", "מוּתֶּרֶת.", "וְלֹא", "מוֹדֵי", "רִבִּי", "יוֹסֵי", "בֶן", "כִּיפֵּר", "שֶׁאִם", "נָתַן", "לָהּ", "הָאַחֲרוֹן", "גֵּט", "לֹא", "פְסָלָהּ", "מִן", "הַכְּהוּנָּה.", "וְהָתַנִּינָן.", "אַף", "עַל", "פִּי", "שֶׁנָּתַן", "לָהּ", "הָאַחֲרוֹן", "גֵּט", "לֹא", "פְסָלָהּ", "מִן", "הַכְּהוּנָּה.", "רַבָּנִין", "דְּקַיסָרִין", "בְּשֵׁם", "רִבִּי", "הִילָא.", "כְּדֵי", "לְבָרֵר", "אִיסּוּרוֹ", "שֶׁל", "רִאשׁוֹן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 58).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-haggai» then decide ((attribution2.drop 87).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rav-zera» then decide ((attribution2.drop 90).take 2 = ["רִבִּי", "זְעִירָה."]) else
  if p = «rabbi-yose-b-kippar» then decide ((attribution2.drop 118).take 5 = ["אֶלָּא", "כְרִבִּי", "יוֹסֵי", "בֶן", "כִּיפֵּר."]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution2.drop 161).take 2 = ["רִבִּי", "הִילָא."]) else
  false

theorem escapeClause (possible : Prop) (exception : Prop) (returnAllowed : Prop) (betrothal : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yose-b-kippar» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    (possible → betrothal → returnAllowed → (hypothesis «shmuel-(amora)» possible exception returnAllowed betrothal ↔ exception)) := by
  refine ⟨by decide, ?_⟩
  unfold hypothesis at *
  grind

theorem limitsOfRescue (possible : Prop) (exception : Prop) (returnAllowed : Prop) (betrothal : Prop) : (participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yose-b-kippar» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    (hypothesis «shmuel-(amora)» possible exception returnAllowed betrothal → ¬exception → returnAllowed → ¬betrothal) := by
  refine ⟨by decide, ?_⟩
  unfold hypothesis at *
  grind

end Talmud.OverseasDocument
