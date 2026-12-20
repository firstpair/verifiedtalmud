import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.HeavenlyVoice
import VerifiedTalmud.TheTwoReportsInSotah
import VerifiedTalmud.TheHareInTheBabylonianList
/-! 9:13:3. Keep the three prophets of the introductory sentence separate from the hearers in the two subsequent anecdotes. Each name occurs once in this roster of roles. Compare the actual letters of the last two words of the announcement to Sotah 33a. The ruler indexed under Gaskalgas has a different two-word name here. The association comes from the parallel story. Compare the order of the two hearers and the position of the ruler’s story. The record of the time now follows Yoḥanan’s announcement of victory. This comparison makes no claim about the dates of the events. -/
namespace Talmud.TheTwoReportsInJerusalemSotah
open Catalog

def words : List String := ["מִשֶׁמֵּתוּ", "נְבִיאִים", "הָאַחֲרוֹנִים", "חַגַּי", "זְכַרְיָה", "וּמַלְאָכִי", "פָּסְקָה", "מֵהֶן", "רוּחַ", "הַקּוֹדֶשׁ.", "אַף", "עַל", "פִּי", "כֵן", "מִשְׁתַּמְּשִׁין", "הָיוּ", "בְּבַת", "קוֹל.", "מַעֲשֶׂה", "שֶׁשָּׁמַע", "שִׁמְעוֹן", "הַצַּדִּיק", "בַּת", "קוֹל", "יוֹצֵא", "מִבֵּית", "קוֹדֶשׁ", "הַקֳּדָשִׁים", "וְאָמַר.", "נֶהֱרַג", "גַּיֻיס", "גוליקס", "וּבָטְלוּ", "גְזֵירוֹתָיו.", "מַעֲשֶׂה", "שֶׁיָּצְאוּ", "נְעָרִים", "לְהִלָּחֵם", "בְּאַנְטִוֹכִיָּא", "וְשָׁמַע", "יוֹחָנָן", "כֹּהֵן", "גָּדוֹל", "בַּת", "קוֹל", "יוֹצֵא", "מִבֵּית", "קוֹדֶשׁ", "הַקֳּדָשִׁים", "וְאוֹמֶרֶת.", "נִצְחוּ", "טַליָיא", "דִּאַגְחוּ", "קְרָבָא", "בְּאַנְטִוֹכִיָּא.", "וְכָתְבוּ", "אוֹתָהּ", "הָעֵת", "וְנָתְנוּ", "בוֹ", "זְמָן", "וְכִיוְונוּ", "שֶׁבְּאוֹתָהּ", "שָׁעָה", "הָיְתָה."]


open HeavenlyVoice TheTwoReportsInSotah TheHareInTheBabylonianList
def hereRuler := (words.drop 30).take 2
def hereCancellation := (words.drop 32).take 2
def prophets : List Person := [«haggai»,«zechariah»,«malachi»]

def inPassage (p : Person) : Bool :=
  if p = «haggai» then decide ((words.drop 3).take 1 = ["חַגַּי"]) else
  if p = «zechariah» then decide ((words.drop 4).take 1 = ["זְכַרְיָה"]) else
  if p = «malachi» then decide ((words.drop 5).take 1 = ["וּמַלְאָכִי"]) else
  if p = «shimon-hatzaddik» then decide ((words.drop 20).take 2 = ["שִׁמְעוֹן", "הַצַּדִּיק"]) else
  if p = «yochanan-the-high-priest» then decide ((words.drop 40).take 3 = ["יוֹחָנָן", "כֹּהֵן", "גָּדוֹל"]) else
  if p = «gaskalgas» then decide ((words.drop 30).take 2 = ["גַּיֻיס", "גוליקס"]) else
  false

theorem distinctRoles :
    (inPassage «haggai» = true ∧
     inPassage «zechariah» = true ∧
     inPassage «malachi» = true ∧
     inPassage «shimon-hatzaddik» = true ∧
     inPassage «yochanan-the-high-priest» = true ∧
     (words.drop 0).take 18 = ["מִשֶׁמֵּתוּ", "נְבִיאִים", "הָאַחֲרוֹנִים", "חַגַּי", "זְכַרְיָה", "וּמַלְאָכִי", "פָּסְקָה", "מֵהֶן", "רוּחַ", "הַקּוֹדֶשׁ.", "אַף", "עַל", "פִּי", "כֵן", "מִשְׁתַּמְּשִׁין", "הָיוּ", "בְּבַת", "קוֹל."] ∧
     (words.drop 18).take 6 = ["מַעֲשֶׂה", "שֶׁשָּׁמַע", "שִׁמְעוֹן", "הַצַּדִּיק", "בַּת", "קוֹל"] ∧
     (words.drop 39).take 6 = ["וְשָׁמַע", "יוֹחָנָן", "כֹּהֵן", "גָּדוֹל", "בַּת", "קוֹל"]) ∧
    (prophets ++ west.map Prod.fst = [«haggai»,«zechariah»,«malachi»,«shimon-hatzaddik»,«yochanan-the-high-priest»] ∧ (prophets ++ west.map Prod.fst).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem sameCancellation :
    (inPassage «shimon-hatzaddik» = true ∧
     inPassage «gaskalgas» = true ∧
     (words.drop 20).take 14 = ["שִׁמְעוֹן", "הַצַּדִּיק", "בַּת", "קוֹל", "יוֹצֵא", "מִבֵּית", "קוֹדֶשׁ", "הַקֳּדָשִׁים", "וְאָמַר.", "נֶהֱרַג", "גַּיֻיס", "גוליקס", "וּבָטְלוּ", "גְזֵירוֹתָיו."]) ∧
    (letters hereCancellation = letters cancellation ∧ letters ruler ≠ letters hereRuler ∧ ruler.length = 1 ∧ hereRuler.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem lastIsDifferent :
    (inPassage «shimon-hatzaddik» = true ∧
     inPassage «yochanan-the-high-priest» = true ∧
     inPassage «gaskalgas» = true ∧
     (words.drop 20).take 4 = ["שִׁמְעוֹן", "הַצַּדִּיק", "בַּת", "קוֹל"] ∧
     (words.drop 29).take 5 = ["נֶהֱרַג", "גַּיֻיס", "גוליקס", "וּבָטְלוּ", "גְזֵירוֹתָיו."] ∧
     (words.drop 40).take 5 = ["יוֹחָנָן", "כֹּהֵן", "גָּדוֹל", "בַּת", "קוֹל"] ∧
     (words.drop 50).take 8 = ["נִצְחוּ", "טַליָיא", "דִּאַגְחוּ", "קְרָבָא", "בְּאַנְטִוֹכִיָּא.", "וְכָתְבוּ", "אוֹתָהּ", "הָעֵת"]) ∧
    (west.map Prod.fst = [«shimon-hatzaddik»,«yochanan-the-high-priest»] ∧ west.map subject = [some «gaskalgas»,none] ∧ west.getLast? = east.head? ∧ (west.getLast?.bind subject) ≠ (east.getLast?.bind subject)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoReportsInJerusalemSotah
