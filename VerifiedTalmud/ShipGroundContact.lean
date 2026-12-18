import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:1:10. Rabbi Yehuda requires the ship to touch ground but accepts the fixed perforated pot discussed in Rabbi Elazar’s report.
MODEL: Test the final contrast between a shifting ship and fixed pot above the ground. Compare the ground test for the ship with coverage of a stationary pot without direct contact.
-/
namespace Talmud.ShipGroundContact
open Catalog

def test (v : Person) (g s : Prop) := v=«rabbi-yehudah-b-ilai» ∧ g ∨ v=«rabbi-elazar-b-pedat» ∧ (g ∨ s)

def attribution10 : List String := ["אָמַר", "רִבִּי", "יוּדָה", "אֵימָתַי", "בִּזְמַן", "שֶׁהַסְּפִינָה", "גוֹשֶׁשֶׁת.", "אָמַר", "רִבִּי", "חַגַּיי", "רִבִּי", "יוּדָה", "כְדַעְתֵּיהּ", "דְּרִבִּי", "יוּדָה", "פוֹטֵר", "בְּמַיִם", "לְפִי", "שֶׁאֵין", "בָּהֶן", "מַמָּשׁ.", "אָמַר", "רִבִּי", "אָבִין", "לֹא", "מִסְתַּבְּרָא", "דְלֹא", "מִחְלְפָא", "שִׁיטָּתֵיהּ.", "לֹא", "הָיְתָה", "אֶת", "הַסְּפִינָה", "גוֹשֶׁשֶׁת", "כְּמִי", "שֶׁהַסְּפִינָה", "גוֹשֶׁשֶׁת.", "לֹא", "הָיְתָה", "סְפִינָה", "גוֹשֶׁשֶׁת", "מַעְשְׂרוֹתֶיהָ", "מֵהֲלָכָה", "תּוֹרְמִין", "מִמֶּנָּה", "עַל", "עָצִיץ", "שֶׁאֵין", "נָקוּב", "וּמֵעָצִיץ", "שֶׁאֵין", "נָקוּב", "עָלֶיהָ.", "כְּהָדָא", "דְתַנֵּי", "עָצִיץ", "שֶׁאֵינוֹ", "נָקוּב", "מַעְשְׂרוֹתָיו", "מֵהֲלָכָה", "וּתְרוּמָתוֹ", "אֵינָהּ", "מְדַמָּעַת", "וְאֵין", "חַיָיבִין", "עָלָיו", "חוֹמֶשׁ.", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "הַקּוֹנֶה", "עָצִיץ", "נָקוּב", "בְּסוּרִיָּא", "אַף", "עַל", "פִּי", "שֶׁלֹּא", "קָנָה", "עָפָר", "שֶׁתַּחְתָּיו", "וְקַרְקַע", "שֶׁעַל", "גַּבָּיו", "קָנָה", "לְחַיְיבוֹ", "לְמַעְשְׂרוֹת", "וְלַשְּׁבִיעִית", "אֲפִילוּ", "נָתוּן", "עַל", "גַּבֵּי", "שְׁתֵּי", "יְתֵידוֹת.", "אַף", "רִבִּי", "יוּדָה", "מוֹדֵי", "בָהּ.", "מָה", "בֵינוֹ", "לְבֵין", "הַסְּפִינָה.", "סְפִינָה", "עוֹלָה", "וְיוֹרֶדֶת", "וְזֶה", "בִמְקוֹמוֹ", "הוּא."]

def participant (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((attribution10.drop 8).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-avin-unspecified» then decide ((attribution10.drop 22).take 2 = ["רִבִּי", "אָבִין"]) else
  if p = «rabbi-ila-jerusalem» then decide ((attribution10.drop 67).take 2 = ["רִבִּי", "הִילָא"]) else
  false

theorem criterion (g s : Prop) :
    (participant «rabbi-haggai» = true ∧
     participant «rabbi-avin-unspecified» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    (test «rabbi-elazar-b-pedat» g s ∧ ¬test «rabbi-yehudah-b-ilai» g s ↔ ¬g ∧ s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-pedat»] at * <;> grind

theorem boundary (g s : Prop) :
    (participant «rabbi-haggai» = true ∧
     participant «rabbi-avin-unspecified» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    (test «rabbi-elazar-b-pedat» g s ∧ test «rabbi-elazar-b-pedat» g (¬s) ↔ test «rabbi-yehudah-b-ilai» g s) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yehudah-b-ilai»,«rabbi-elazar-b-pedat»] at * <;> grind

end Talmud.ShipGroundContact
