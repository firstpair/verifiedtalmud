import VerifiedTalmud.Catalog
/-! 3:8:1–2. The first flag says the item is a Temple vessel, the second that it is the golden or copper altar. All need immersion except the altars, which Rabbi Eliezer treats like the ground and the Sages as plated. The first flag says the matter concerns sacred food, the second that the liquid would render something else impure. For terumah a doubtful liquid that would render others impure is pure; for sacred food it is impure. Rebbi Ba is the catalog’s Rabbi Abba; Rebbi Bun bar Ḥiyya is the catalog’s Rebbi Abun bar Ḥiyya. -/
namespace Talmud.AltarsExemptFromImmersion
open Catalog

def paragraph1 : List String := ["משנה:", "כֵּיצַד", "מַעֲבִירִין", "עַל", "טַהֲרַת", "הָעֲזָרָה.", "מַטְבִּילִין", "אֶת", "הַכֵּלִים", "שֶׁהָיוּ", "בַּמִּקְדָּשׁ.", "הָיוּ", "לָהֶן", "שְׁנִיִּים", "וּשְׁלִישִׁים", "שֶׁאִם", "נִטְמְאוּ", "הָרִאשׁוֹנִים", "יָבִיאוּ", "שְׁנִיִּים", "תַּחְתֵּיהֶן.", "כָּל", "הַכֵּלִים", "שֶׁהָיוּ", "בַּמִּקְדָּשׁ", "טְעוּנִין", "טְבִילָה", "חוּץ", "מִמִּזְבַּח", "הַזָּהָב", "וּמִזְבַּח", "הַנְּחֹשֶׁת", "מִפְּנֵי", "שֶׁהֵן", "כַּקַּרְקַע", "דִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר.", "וַחֲכָמִים", "אוֹמְרִים", "מִפְּנֵי", "שֶׁהֵן", "מְצוּפִּין."]
def paragraph2 : List String := ["הלכה:", "וְכֵלִים", "טְעוּנִין", "טְבִילָה.", "אָמַר", "רִבִּי", "בָּא.", "אֲנִי", "אוֹמֵר.", "שֶׁמָּא", "שֶׁהָיָה", "שָׁם", "אֶחָד", "מִן", "הַכֵּלִים", "שֶׁלֹּא", "הוּזָּה.", "מֵעַתָּה", "נָחוּשׁ", "לְכוּלָּן.", "אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה.", "אֲנִי", "אוֹמֵר.", "שֶׁהָיָה", "שָׁם", "אֶחָד", "מִן", "הַכֹּהֲנִים", "שֶׁיָּצָא", "לְדַבֵּר", "עִם", "הָאִשָּׁה", "עַל", "עִיסְקֵי", "קִינָּהּ", "וְנִתְזָה", "צִינּוֹרָה", "שֶׁלְרוֹק", "מִתּוֹךְ", "פִּיהָ", "עַל", "בְּגָדָיו", "וְטִימָּתוֹ.", "מֵעַתָּה", "נָחוּשׁ", "לְכוּלָּם.", "תִּיפְתָּר", "בְּשֶׁנִּיטְמָא", "בִסְפֵק", "מַשְׁקִין.", "תַּמָּן", "תַּנִּינָן.", "סְפֵק", "מַשְׁקִין", "לִטַּמֵּא", "טָמֵא.", "וּלְטַמֵּא", "טָהוֹר.", "תַּמָּן", "בִּתְרוּמָה", "וְכָאן", "בַּקּוֹדֶשׁ.", "חוֹמֶר", "הוּא", "בַקּוֹדֶשׁ."]

def words : List String := paragraph1 ++ paragraph2
abbrev needsImmersion (templeVessel altar : Bool) := templeVessel && !altar
abbrev doubtImpure (holy toRenderOthers : Bool) := holy || !toRenderOthers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 35).take 3 = ["דִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר."]) else
  if p = «rabbi-abba» then decide ((words.drop 47).take 3 = ["אָמַר", "רִבִּי", "בָּא."]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 63).take 5 = ["אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה."]) else
  false

theorem textualCase (v a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 27).take 5 = ["חוּץ", "מִמִּזְבַּח", "הַזָּהָב", "וּמִזְבַּח", "הַנְּחֹשֶׁת"]) ∧
    (needsImmersion v a = true ↔ v = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases a <;> decide

theorem consequence (h r : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-abba» = true ∧
     inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 105).take 3 = ["תַּמָּן", "בִּתְרוּמָה", "וְכָאן"]) ∧
    (doubtImpure h r = false ↔ h = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

end Talmud.AltarsExemptFromImmersion
