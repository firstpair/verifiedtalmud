import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 1:1:24–25. His report of the Houses: Beit Shammai need a door at each end, Beit Hillel a door at one end and a door frame at the other. Shmuel rules with Hananya. The flags mark Beit Hillel’s view, doors at both ends, and a frame. Rebbi Zeira in Rav Hisda’s name: yes, if within three handbreadths. The two unnamed Amoraim differ on whether they must be strong; the last flag takes the stricter one. -/
namespace Talmud.DoorsAtBothEndsOfThePublicDomain
open Catalog

def paragraph24 : List String := ["חֲנַנְיָה", "בֶּן", "אֲחִי", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר.", "בֵּית", "שַׁמַּי", "אוֹמְרִים.", "דֶּלֶת", "מִיכָּן", "וְדֶּלֶת", "מִיכָּן.", "וּכְשֶׁהוּא", "מַכְנִיס", "מוֹצִיא", "וְנוֹעֵל.", "וּבֵית", "הִלֵּל", "אוֹמְרִים.", "דֶּלֶת", "מִיכָּן", "וְצוּרַת", "פֶּתַח", "מִיכָּן.", "אָמַר", "שְׁמוּאֵל.", "הֲלָכָה", "כְחֲנַנְיָה", "בֶּן", "אֲחִי", "רִבִּי", "יְהוֹשֻׁעַ.", "וְלֹא", "דָא", "הִיא", "קַדְמִיָיתָא.", "אָמַר", "רִבִּי", "בָּא.", "עַל", "יְדֵי", "דֶלֶת", "הוּא", "נִנְעוֹל.", "הוֹרֵי", "רִבִּי", "אָחָא", "בְּהָהֵן", "דַּעֲבַד", "צוּרַת", "פֶּתַח", "שֶׁהוּא", "צָרִיךְ", "לְהִיכָּנֵס", "לִפְנִים", "מֵאַרְבַּע", "אַמּוֹת.", "רִבִּי", "אַיְיבוֹן", "הוֹרֵי", "כְהָהֵן."]
def paragraph25 : List String := ["רִבִּי", "זְעִירָה", "בְשֵׁם", "רַב", "חִסְדָּא.", "יְתֵידוֹת", "הַיּוֹצְאוֹת", "מִכּוֹתְלֵי", "הַמָּבוֹי", "אָדָם", "נוֹתֵן", "עֲלֵיהֶן", "אֶת", "הַקּוֹרָה", "וּמַתִּיר", "אֶת", "הַמָּבוֹי.", "וְהֵן", "שֶׁיְּהוּ", "בְתוֹךְ", "שְׁלֹשָׁה", "לְכוֹתְלֵי", "הַמָּבוֹי.", "תְּרֵין", "אֲמוֹרִין.", "חַד", "אָמַר.", "וְהֵן", "שֶׁיִּהְיוּ", "בְּרִיאוֹת", "כְּדֵי", "לְקַבֵּל", "אֶת", "הַקּוֹרָה", "וְאָרִיחֶיהָ.", "וְחָרָנָה", "אָמַר.", "אֲפִילוּ", "אֵינָן", "בְּרִיאוֹת", "לְקַבֵּל", "אֶת", "הַקּוֹרָה", "וְאָרִיחֶיהָ.", "רִבִּי", "זְעִירָה", "בָעֵי.", "תַּחַת", "הַקּוֹרָה", "אָסוּר", "וּמַתִּיר", "אֵֶת", "הַמָּבוֹי.", "אָמַר", "רִבִּי", "אָחָא", "בַּר", "עוּלָּה.", "וְלָמָּה", "לֹא", "אָמַר", "לֵיהּ.", "וְלֹא", "אַשְׁכַּחְנָן", "כֵּן", "עַל", "דְּשְׁמוּאֵל.", "דְּאָמַר", "שְׁמוּאֵל.", "תַּחַת", "הַקּוֹרָה", "אָסוּר", "וּמַתִּיר", "אֶת", "הַמָּבוֹי.", "רִבִּי", "זְעִירָה", "בְשֵׁם", "שְׁמוּאֵל.", "תַּחַת", "הַקּוֹרָה", "וּבֵין", "לְחַיִים", "נִידּוֹן", "כְּאַסְקוּפָּה."]

def words : List String := paragraph24 ++ paragraph25
abbrev permitted (hillel doorBothSides doorFrame : Bool) := doorBothSides || (hillel && doorFrame)
abbrev pegsServe (withinThree strong strictView : Bool) := withinThree && (strong || !strictView)

def inPassage (p : Person) : Bool :=
  if p = «hananyah-nephew-of-rabbi-yehoshua» then decide ((words.drop 0).take 5 = ["חֲנַנְיָה", "בֶּן", "אֲחִי", "רִבִּי", "יְהוֹשֻׁעַ"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 26).take 1 = ["שְׁמוּאֵל."]) else
  if p = «rav-zera» then decide ((words.drop 63).take 1 = ["זְעִירָה"]) else
  if p = «rav-chisda» then decide ((words.drop 66).take 1 = ["חִסְדָּא."]) else
  false

theorem textualCase (h f : Bool) :
    (inPassage «hananyah-nephew-of-rabbi-yehoshua» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 9).take 3 = ["דֶּלֶת", "מִיכָּן", "וְדֶּלֶת"]) ∧
    (permitted false false f = false ∧ permitted true false true = true ∧ permitted h true f = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

theorem consequence (s v : Bool) :
    (inPassage «hananyah-nephew-of-rabbi-yehoshua» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 67).take 4 = ["יְתֵידוֹת", "הַיּוֹצְאוֹת", "מִכּוֹתְלֵי", "הַמָּבוֹי"]) ∧
    (pegsServe false s v = false ∧ pegsServe true true v = true ∧ pegsServe true false true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

end Talmud.DoorsAtBothEndsOfThePublicDomain
