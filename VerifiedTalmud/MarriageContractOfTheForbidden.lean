import VerifiedTalmud.Catalog
/-! 9:4:8–9. The flags record a prohibition of the Torah and a need for reinforcement. Rules of the scribes need reinforcement, so the women forbidden by them lose it. The first flag selects Rabbi Yoḥanan’s view; false selects Rabbi Lazar’s, who argues from the order to divorce her. Rabbi Lazar is taken as ben Pedat, Rabbi Yoḥanan’s colleague. -/
namespace Talmud.MarriageContractOfTheForbidden
open Catalog

def paragraph8 : List String := ["מַה", "בֵין", "אֵילּוּ", "לָאֵילּוּ.", "אֵלֶּא", "עַל", "יְדֵי", "שֶׁהֵן", "דִּבְרֵי", "תוֹרָה", "וְאֵין", "דִּבְרֵי", "תוֹרָה", "צְרִיכִין", "חִיזּוּק", "לְפִיכָךְ", "יֵשׁ", "לָהֶן", "כְּתוּבָּה.", "וְאֵילּוּ", "עַל", "יְדֵי", "שֶׁהֵן", "דִּבְרֵי", "סוֹפְרִין", "וְדִבְרֵי", "סוֹפְרִין", "צְרִיכִין", "חִיזּוּק", "לְפִיכָךְ", "אֵין", "לָהֶן", "כְּתוּבָּה.", "אִית", "דְּבָעֵי", "מֵימַר.", "אֵיּלּוּ", "עַל", "יְדֵי", "שֶׁקְּנָסָן", "בְּיָדָן", "וּבְיַד", "הַוְולָד", "וְלֹא", "קָנְסוּ", "בָהֶן", "דָּבָר", "אַחֵר", "לְפִיכָךְ", "יֵשׁ", "לָהֶן", "כְּתוּבָּה.", "וְאֵיּלּוּ", "עַל", "יְדֵי", "שֶׁאֵין", "קְנָסָן", "בְּיָדָן", "וּבְיַד", "הַוְולָד", "וְקָנְסוּ", "בָהֶן", "דָּבָר", "אַחֵר", "לְפִיכָךְ", "אֵין", "לָהֶן", "כְּתוּבָּה.", "מַה", "נְפַק", "מִן", "בֵּינֵיהוֹן.", "הַמַּחֲזִיר", "אֶת", "גְּרוּשָׁתוֹ", "מִשֶּׁנִּישֵּׂאת.", "מָאן", "דְּאָמַר.", "אֵילּוּ", "עַל", "יְדֵי", "שֶׁהֵן", "דִּבְרֵי", "תוֹרָה.", "וְזוֹ", "הוֹאִיל", "וְהוּא", "דְבַר", "תּוֹרָה", "לְפִיכָךְ", "יֵשׁ", "לָהּ", "כְּתוּבָּה.", "וְאִית", "דְּבָעֵי", "מֵימַר.", "אֵיּלּוּ", "עַל", "יְדֵי", "שֶׁקְּנָסָן", "בְּיָדָן", "וּבְיַד", "הַוְולָד.", "וְזֶה", "הוֹאִיל", "וְאֵין", "קְנָסָהּ", "בְּיָדוֹ", "וּבְיַד", "הַוְולָד", "לְפִיכָךְ", "אֵין", "לָהּ", "כְּתוּבָּה."]
def paragraph9 : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "אָמַר.", "רִבִּי", "זְעִירָה", "וְרִבִּי", "הִילָא", "תְּרֵיהוֹן", "אָמְרִין.", "בִּמְזוֹנוֹת", "פְּלִיגִין.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "יֵשׁ", "לָהּ", "מְזוֹנוֹת.", "אָמַר", "לֵיהּ", "רִבִּי", "לָעְזָר.", "אוֹמְרִים", "לָהּ.", "הוֹצִיא.", "וְאַתְּ", "אָמַר", "הָכֵין.", "הֲווֹן", "בָּעִיָין", "מֵימַר", "כֵּן.", "בִּתְנַיֵי", "כְּתוּבָּה", "פְלִיגִין.", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁאֵין", "לָהּ", "מְזוֹנוֹת.", "בְּיוֹרְשֶׁיהָ", "קָנְסוּ", "לֹא", "כָּל", "שֶׁכֵּן", "בָּהּ.", "וּמָאן", "דָּמַר.", "בִּמְזוֹנוֹת", "פְּלִיגִין.", "הָא", "בִּתְנַיֵי", "כְּתוּבָּה", "לא.", "לָמָּה.", "בָּהּ", "קָנְסוּ", "וְלֹא", "קָנְסוּ", "בְיוֹרְשֶׁיהָ."]

def words : List String := paragraph8 ++ paragraph9
abbrev hasKetubah (ofTorah needsSupport : Bool) := ofTorah && !needsSupport
abbrev upkeep (yohananView toldToDivorce : Bool) := yohananView || !toldToDivorce

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 115).take 3 = ["יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rav-zera» then decide ((words.drop 119).take 2 = ["רִבִּי", "זְעִירָה"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 121).take 2 = ["וְרִבִּי", "הִילָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 127).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 135).take 2 = ["רִבִּי", "לָעְזָר."]) else
  false

theorem textualCase (t n : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 10).take 8 = ["וְאֵין", "דִּבְרֵי", "תוֹרָה", "צְרִיכִין", "חִיזּוּק", "לְפִיכָךְ", "יֵשׁ", "לָהֶן"]) ∧
    (hasKetubah t n = true ↔ t = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases n <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 127).take 6 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "יֵשׁ", "לָהּ", "מְזוֹנוֹת."]) ∧
    (upkeep true d = true ∧ (upkeep false d = true ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MarriageContractOfTheForbidden
