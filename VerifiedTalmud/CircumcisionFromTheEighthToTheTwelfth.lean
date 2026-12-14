import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19:5:1–2. The flag says he was born at dusk; the number counts the further days pushed back by Shabbat and holidays. Normally the eighth; born at dusk the ninth; at dusk on Friday the tenth; with a Sunday holiday the eleventh; with the two days of Rosh HaShana the twelfth. If she gave birth and then converted he is circumcised on the day; if she converted and then gave birth, on the eighth. Jacob of Kefar Nevoraya then asks Rebbi Ḥaggai about a child born at dusk. -/
namespace Talmud.CircumcisionFromTheEighthToTheTwelfth
open Catalog

def paragraph1 : List String := ["משנה:", "קָטָן", "נִימּוֹל", "לִשְׁמוֹנָה", "לְתִשְׁעָה", "לַעֲשָׂרָה", "לְאַחַד", "עָשָׂר", "לִשְׁנֵים", "עָשָׂר", "לֹא", "פָחוֹת", "וְלֹא", "יוֹתֵר.", "כְּדַרְכּוֹ", "לִשְׁמוֹנָה.", "נוֹלַד", "בֵּין", "הַשְּׁמָשׁוֹת", "נִימּוֹל", "לְתִשְׁעָה.", "בֵּין", "הַשְּׁמָשׁוֹת", "עֶרֶב", "שַׁבָּת", "נִימּוֹל", "לַעֲשָׂרָה.", "יֹום", "טוֹב", "לְאַחַר", "שַׁבָּת", "נִימּוֹל", "לְאַחַד", "עָשָׂר.", "שְׁנֵי", "יָמִים", "טוֹבִים", "שֶׁל", "רֹאשׁ", "הַשָּׁנָה", "נִימּוֹל", "לִשְׁנֵים", "עָשָׂר.", "קָטָן", "הַחוֹלֶה", "אֵין", "מוֹלִין", "אוֹתוֹ", "עַד", "שֶׁיַּבְרִיא:"]
def paragraph2 : List String := ["הלכה:", "יֵשׁ", "קָטָן", "נִימּוֹל", "לְיוֹמוֹ.", "הֵיךְ", "עֲבִידָא.", "יָלְדָה", "וְאַחַר", "כָּךְ", "נִתְגַּיְירָה", "נִימּוֹל", "לְיוֹמוֹ.", "נִתְגַּיְירָה", "וְאַחַר", "כָּךְ", "יָלְדָה", "נִימּוֹל", "לִשְׁמוֹנָה.", "יַעֲקֹב", "אִישׁ", "כְּפַר", "נַבּוֹרַיָיא", "שָׁאַל", "לְרִבִּי", "חַגַּיי.", "מֵעַתָּה", "נוֹלָד", "בֵּין", "הַשְּׁמָשׁוֹת", "נִימּוֹל", "בֵּין", "הַשְּׁמָשׁוֹת.", "אָמַר", "לֵיהּ.", "אִילּוּ", "הֲוִינָן", "אֲנָא", "וְאַתְּ", "עָלִין", "בְּחַד", "תִּרְעָא", "דִּלְמָא", "הֲוִינָן", "יָכְלִין", "מְכַוְונָה."]

def words : List String := paragraph1 ++ paragraph2
abbrev circumcisionDay (bornAtDusk : Bool) (holidayDelay : Nat) : Nat := (if bornAtDusk then 9 else 8) + holidayDelay
abbrev convertsSonDay (convertedBeforeBirth : Bool) : Nat := if convertedBeforeBirth then 8 else 1

def inPassage (p : Person) : Bool :=
  if p = «yaakov-of-kefar-nevoraya» then decide ((words.drop 69).take 4 = ["יַעֲקֹב", "אִישׁ", "כְּפַר", "נַבּוֹרַיָיא"]) else
  if p = «rabbi-haggai» then decide ((words.drop 73).take 3 = ["שָׁאַל", "לְרִבִּי", "חַגַּיי."]) else
  false

theorem textualCase  :
    (inPassage «yaakov-of-kefar-nevoraya» = true ∧
     inPassage «rabbi-haggai» = true ∧
     (words.drop 10).take 4 = ["לֹא", "פָחוֹת", "וְלֹא", "יוֹתֵר."]) ∧
    (circumcisionDay false 0 = 8 ∧ circumcisionDay true 1 = 10 ∧ circumcisionDay true 3 = 12) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yaakov-of-kefar-nevoraya» = true ∧
     inPassage «rabbi-haggai» = true ∧
     (words.drop 57).take 6 = ["יָלְדָה", "וְאַחַר", "כָּךְ", "נִתְגַּיְירָה", "נִימּוֹל", "לְיוֹמוֹ."]) ∧
    (convertsSonDay false = 1 ∧ convertsSonDay true = 8) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CircumcisionFromTheEighthToTheTwelfth
