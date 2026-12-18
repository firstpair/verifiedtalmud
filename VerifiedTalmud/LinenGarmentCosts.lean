import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:6:9–10. The counts are those Rabbi Naḥman reports in Rabbi Mana’s name. Rabbi Yishmael ben Piabi’s cost one hundred maneh and Rabbi Elazar ben Ḥarsom’s two myriads. -/
namespace Talmud.LinenGarmentCosts
open Catalog

def paragraph9 : List String := ["וְאֵין", "שֵׁינִי", "שֶׁל", "פִּילוּסִין", "יָפֶה", "מִן", "הָרִאשׁוֹן", "שֶׁלְהִנְדְּוְין.", "מִשֵׁם", "מִילָּה", "דְשָׁמְעָה", "פַרוטֵי.", "תַּמָּן", "תַּנִּינָן.", "הָרִאשׁוֹן", "שֶׁבָּרִאשׁוֹן", "אֵין", "לְמַעְלָה", "מִמֶּנּוּ.", "[הַשֵּׁנִי", "שֶׁבָּרִאשׁוֹן", "וְהָרִאשׁוֹן", "שֶׁבַּשֵּׁנִי", "שָׁוִין.]", "וְאֵין", "שֵׁינִי", "שֶׁבָּרִאשׁוֹן", "יָפֶה", "מִן", "הָרִאשׁוֹן", "שֶׁבַּשֵּׁינִי.", "מִשֵׁם", "מִילָּה", "דְשָׁמְעָה", "פַרוטֵי.", "מַאי", "כְדוֹן.", "רִבִּי", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "מָנָא.", "בְּשַׁחַר", "כְּתוּב", "בַּד", "בַּד", "אַרְבָּעָה", "פְעָמִים.", "וּבְמִנְחָה", "כָתוּב", "בַּד."]
def paragraph10 : List String := ["מַעֲשֶׂה", "בֵירִבִּי", "יִשְׁמָעֵאל", "בֶּן", "פִיאַבִּי", "שֶׁלָּבַשׁ", "כֻּתָּנוֹת", "בְּמֵאָה", "מְנָה", "וְעָלָה", "וְהִקְרִיב", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ.", "מַעֲשֶׂה", "בְרִבִּי", "אֶלְעָזָר", "בֶּן", "חַרְסוֹם", "שֶׁלָּבַשׁ", "כּוּתָּנוֹת", "בִּשְׁתֵּי", "רִיבּוֹא", "וְעָלָה", "וְהִקְרִיב", "עַל", "גַּבֵּי", "הַמִּזְבֵּחַ.", "וְהוֹרִידוּ", "אוֹתוֹ", "אֶחָיו", "הַֹכֹּהֲנִים", "שֶׁהָיָה", "נִרָאֶה", "מִתּוֹכָהּ", "עָרוּם.", "מֶה", "עָשָׂה.", "מִילֵּא", "אוֹתָהּ", "מַיִם", "וְסָבַב", "אֶת", "הַמִּזְבֵּחַ", "שֶׁבַע", "פְּעָמִים."]

def words : List String := paragraph9 ++ paragraph10


def inPassage (p : Person) : Bool :=
  if p = «yishmael-ben-pavi» then decide ((words.drop 53).take 3 = ["יִשְׁמָעֵאל", "בֶּן", "פִיאַבִּי"]) else
  if p = «rabbi-elazar-b-charsum» then decide ((words.drop 67).take 3 = ["אֶלְעָזָר", "בֶּן", "חַרְסוֹם"]) else
  false


def participant (p : Person) : Bool :=
  if p = «nahman-linen» then decide ((paragraph9.drop 37).take 2 = ["רִבִּי", "נַחְמָן"]) else
  if p = «mana-yoma-garments» then decide ((paragraph9.drop 40).take 2 = ["רִבִּי", "מָנָא."]) else
  false

theorem textualCase (m a : Nat) :
    (participant «nahman-linen» = true ∧
     participant «mana-yoma-garments» = true) ∧
    ((inPassage «yishmael-ben-pavi» = true ∧
     inPassage «rabbi-elazar-b-charsum» = true ∧
     (words.drop 42).take 6 = ["בְּשַׁחַר", "כְּתוּב", "בַּד", "בַּד", "אַרְבָּעָה", "פְעָמִים."] ∧
     (words.drop 48).take 3 = ["וּבְמִנְחָה", "כָתוּב", "בַּד."]) ∧
    (m = 4 → a = 1 → m = a + 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p c : Nat) :
    (participant «nahman-linen» = true ∧
     participant «mana-yoma-garments» = true) ∧
    ((inPassage «yishmael-ben-pavi» = true ∧
     inPassage «rabbi-elazar-b-charsum» = true ∧
     (words.drop 58).take 2 = ["בְּמֵאָה", "מְנָה"] ∧
     (words.drop 72).take 2 = ["בִּשְׁתֵּי", "רִיבּוֹא"]) ∧
    (p = 100 → c = 2 * 10000 → p < c)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LinenGarmentCosts
