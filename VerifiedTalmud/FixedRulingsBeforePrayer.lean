import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 5:1:4. Rabbi answers four for sancta and three for teruma. Avdan, who asks, and Rav Yirmeya are not identified here. Zeor bar Ḥinena is taken as the Zeira bar Ḥinena of the catalog. Grain brought in with its chaff is exempt, and one may arrange this on purpose. -/
namespace Talmud.FixedRulingsBeforePrayer
open Catalog

def words : List String := ["רַב", "יִרְמְיָה", "אָמַר", "לֹא", "יַעֲמוֹד", "אָדָם", "וְיִתְפַּלֵּל", "אֶלָּא", "מִתּוֹךְ", "דִּין", "שֶׁל", "הֲלָכָה.", "רַב", "יִרְמְיָה", "אָמַר", "הָעוֹסֵק", "בְּצוֹרְכֵי", "צִיבּוּר", "כְּעוֹסֵק", "בְּדִבְרֵי", "תוֹרָה.", "רַב", "חוּנָה", "אָמַר", "הָרוֹאָה", "טִיפָּה", "כְּעֵין", "הַחַרְדָּל", "יוֹשֶׁבֶת", "וּמְשַׁמֶּרֶת", "עָלָיו", "שִׁבְעָה", "נְקִיִים", "וְקָאִים", "וּמַצְלִי.", "זְעוֹר", "בַּר", "חִינְנָא", "אָמַר", "הַמֵּקִיז", "דָּם", "בַּקֳּדָשִׁים", "מָעַל.", "עוֹד", "הוּא", "מֵהֲלָכוֹת", "קְצוּבוֹת.", "תַּנִּי", "בַּר", "קַפָּרָא", "אָמַר", "אַחַד", "עָשָׂר", "יוֹם", "שֶׁבֵּין", "נִידָּה", "לְנִידָּה", "הֲלָכָה", "לְמֹשֶׁה", "מִסִּינָי.", "תַּנִּי", "רִבִּי", "הוֹשַׁעְיָה", "מַרְבֶּה", "אָדָם", "דָּגָן", "בְּתֶבֶן", "וּמַעֲרִים", "עָלָיו", "לְפוֹטְרוֹ", "מִן", "הַמַּעְשְׂרוֹת.", "אַבְדָּן", "שָׁאַל", "לְרִבִּי", "כַּמָּה", "מַעֲלוֹת", "בַּקּוֹדֶשׁ.", "וְהוּא", "אָמַר", "לֵיהּ", "אַרְבַּע.", "וְכַמָּה", "מַעֲלוֹת", "בִּתְרוּמָה.", "וְהוּא", "אָמַר", "לֵיהּ", "שָׁלֹשׁ", "וְקָאִים", "וּמַצְלִי."]

abbrev exemptFromTithes (broughtInChaff contrived : Bool) := broughtInChaff

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 21).take 2 = ["רַב", "חוּנָה"]) else
  if p = «zeira-b-hinena» then decide ((words.drop 35).take 3 = ["זְעוֹר", "בַּר", "חִינְנָא"]) else
  if p = «bar-kappara» then decide ((words.drop 48).take 2 = ["בַּר", "קַפָּרָא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 61).take 2 = ["רִבִּי", "הוֹשַׁעְיָה"]) else
  if p = «rabi» then decide ((words.drop 74).take 1 = ["לְרִבִּי"]) else
  false

theorem textualCase (kodesh teruma : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «zeira-b-hinena» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 75).take 7 = ["כַּמָּה", "מַעֲלוֹת", "בַּקּוֹדֶשׁ.", "וְהוּא", "אָמַר", "לֵיהּ", "אַרְבַּע."] ∧
     (words.drop 85).take 4 = ["וְהוּא", "אָמַר", "לֵיהּ", "שָׁלֹשׁ"]) ∧
    (kodesh = 4 → teruma = 3 → kodesh - teruma = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «zeira-b-hinena» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 63).take 9 = ["מַרְבֶּה", "אָדָם", "דָּגָן", "בְּתֶבֶן", "וּמַעֲרִים", "עָלָיו", "לְפוֹטְרוֹ", "מִן", "הַמַּעְשְׂרוֹת."]) ∧
    (exemptFromTithes true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FixedRulingsBeforePrayer
