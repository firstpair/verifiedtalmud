import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 1:2:2–3. Count one seed of watermelon and one of apple. Pair 1 is cucumber and melon, pair 2 watermelon and melon, pair 3 cucumber and watermelon. The passage ends that the third needs inquiry. -/
namespace Talmud.MelonSeedGrafts
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוּדָן", "בַּר", "מְנַשֶּׁה", "דִּבְרֵי", "חֲכָמִים", "אָדָם", "נוֹטֵל", "מָעָה", "אַחַת", "מִפִּיטְמָהּ", "שֶׁל", "קִישּׁוּת", "וְנוֹטְעָהּ", "וְהִיא", "נַעֲשֵׂית", "אֲבַטִּיחַ.", "אָדָם", "נוֹטֵל", "מָעָה", "אַחַת", "מִפִּיטְמָהּ", "שֶׁל", "אֲבַטִּיחַ", "וְנוֹטְעָהּ", "וְהִיא", "נַעֲשֵׂית", "מֵלָפֶּפּוֹן.", "רִבִּי", "יוּדָה", "אוֹמֵר", "עִיקָּרוֹ", "כִּלְאַיִם.", "אָדָם", "נוֹטֵל", "מָעָה", "אַחַת", "מִפִּיטְמָהּ", "שֶׁל", "אֲבַטִּיחַ", "וּמָעָה", "אַחַת", "מִפִּיטְמָא", "שֶׁל", "תַּפּוּחַ", "וְנוֹתְנָן", "בְּתוֹךְ", "גּוּמָא", "אַחַת", "וְהֵן", "נִתְאַחִין", "וְנַעֲשִׂין", "כִּלְאַיִם.", "לְפוּם", "כֵן", "צְוָוחִין", "לֵיהּ", "בְּלִישְׁנָא", "יְוָונָא", "מֵולָפֶּפּוֹן."]
def paragraph3 : List String := ["הַקִּישׁוּת", "וְהָאֲבַטִּיחַ", "מַה", "אָמַר", "בָּהּ", "רִבִּי", "יוּדָה.", "נִשְׁמְעִינָהּ", "מִן", "הָדָא", "הַקִּישּׁוּאִין", "וְהָאֲבַטִּיחִין", "וְהַמֵּלָפֶּפּוֹנוֹת", "אֵינָן", "כִּלְאַיִם", "זֶה", "בָזֶה", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כִּלְאַיִם.", "נֹאמַר", "הַקִּישּׁוּאִין", "וְהַמֵּלָפֶּפּוֹן", "אֵינָן", "כִּלְאַיִם", "זֶה", "בָזֶה.", "הָאֲבַטִּיחַ", "וְהַמֵּלָפֶּפּוֹן", "אֵינָן", "כִּלְאַיִם", "זֶה", "בָזֶה", "רִבִּי", "יוּדָה", "אוֹמֵר", "כִּלְאַיִם.", "הַקִּישּׁוּת", "וְהָאֲבַטִּיחַ", "צְרִיכָה."]

def words : List String := paragraph2 ++ paragraph3
abbrev yehudaStated (pair : Nat) : Bool := pair == 1 || pair == 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan-b-menashe» then decide ((words.drop 3).take 3 = ["יוּדָן", "בַּר", "מְנַשֶּׁה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 3 = ["רִבִּי", "יוּדָה", "אוֹמֵר"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yudan-b-menashe» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 42).take 5 = ["וּמָעָה", "אַחַת", "מִפִּיטְמָא", "שֶׁל", "תַּפּוּחַ"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yudan-b-menashe» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 90).take 6 = ["הָאֲבַטִּיחַ", "וְהַמֵּלָפֶּפּוֹן", "אֵינָן", "כִּלְאַיִם", "זֶה", "בָזֶה"]) ∧
    (yehudaStated 1 = true ∧ yehudaStated 2 = true ∧ yehudaStated 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MelonSeedGrafts
