import VerifiedTalmud.Catalog
/-! 3:3:1. Count one violation for a nonempty breach of a general oath and one per separately specified kind consumed. Assume the oath can take effect. Both bread and drink examples have three kinds. Separate the threshold dispute. In the discussion Yoḥanan allows an inclusive oath to add a prohibition in the case raised, while ben Lakish disallows even the inclusive case. No conclusions about repeated consumption are required. -/
namespace Talmud.OneOathOrAnEnumeration
open Catalog

def words : List String := ["משנה:", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "וְאָכַל", "פַּת", "חִטִּים", "וּפַת", "שְׂעוֹרִים", "וּפַת", "כּוּסְמִין", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "פַּת", "חִטִּים", "וּפַת", "שְׂעוֹרִים", "וּפַת", "כּוּסְמִין", "וְאָכַל", "חַיָּיב", "עַל", "כָּל", "אַחַת", "וְאַחַת:", "שְׁבוּעָה", "שֶׁלֹּא", "אֶשְׁתֶּה", "וְשָׁתָה", "מַשְׁקִין", "הַרְבֵּה", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "שְׁבוּעָה", "שֶׁלֹּא", "אֶשְׁתֶּה", "יַיִן", "וְשֶׁמֶן", "וּדְבַשׁ", "וְשָׁתָה", "חַיָיב", "עַל", "כָּל", "אַחַת", "וְאַחַת:"]
def context3s3p2 : List String := ["הלכה:", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "כול׳.", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "פַּת.", "וּכְרָכָהּ", "בָעֲלֵי", "קָנִים", "וָעֲלֵי", "גְפָנִים", "וְאָכַל.", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת.", "שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "פַּת", "וְחַרְצָנִין", "וְזָגִין.", "וּכְרָכָהּ", "בְּחַרְצָנִין", "וְזָגִין.", "חַיָיב", "עַל", "כָּל", "אַחַת", "וָאַחַת.", "וְאִם", "הָיָה", "נָזִיר", "חַיָיב", "שָׁלֹשׁ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "בְּכוֹלֵל.", "אֲבָל", "בָּפוֹרֵט", "אֵין", "שְׁבוּעוֹת", "חָלוֹת", "עַל", "אִיסּוּרִין.", "רֵישׁ", "לָקִישׁ", "אָמַר.", "אֲפִילוּ", "בְכוֹלֵל", "אֵין", "שְׁבוּעוֹת", "חָלוֹת", "עַל", "הָאִיסּוּרִין."]


def liabilities (listed : Bool) (kinds : Nat) := if listed then kinds else min 1 kinds
def overlays (inclusive yohanan : Bool) := inclusive && yohanan

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context3s3p2.drop 38).take 4 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "בְּכוֹלֵל."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context3s3p2.drop 49).take 3 = ["רֵישׁ", "לָקִישׁ", "אָמַר."]) else
  false

theorem oneAndThree (n : Nat) :
    ((words.drop 4).take 11 = ["וְאָכַל", "פַּת", "חִטִּים", "וּפַת", "שְׂעוֹרִים", "וּפַת", "כּוּסְמִין", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת."] ∧
     (words.drop 15).take 15 = ["שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "פַּת", "חִטִּים", "וּפַת", "שְׂעוֹרִים", "וּפַת", "כּוּסְמִין", "וְאָכַל", "חַיָּיב", "עַל", "כָּל", "אַחַת", "וְאַחַת:"] ∧
     (words.drop 40).take 12 = ["שְׁבוּעָה", "שֶׁלֹּא", "אֶשְׁתֶּה", "יַיִן", "וְשֶׁמֶן", "וּדְבַשׁ", "וְשָׁתָה", "חַיָיב", "עַל", "כָּל", "אַחַת", "וְאַחַת:"]) ∧
    (liabilities true n - liabilities false n = n - 1 ∧ liabilities true 3 = liabilities false 3 + 2) := by
  refine ⟨by decide, ?_⟩
  simp [liabilities] <;> omega

theorem priorRestriction (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context3s3p2.drop 52).take 7 = ["אֲפִילוּ", "בְכוֹלֵל", "אֵין", "שְׁבוּעוֹת", "חָלוֹת", "עַל", "הָאִיסּוּרִין."] ∧
     (words.drop 1).take 14 = ["שְׁבוּעָה", "שֶׁלֹּא", "אוֹכַל", "וְאָכַל", "פַּת", "חִטִּים", "וּפַת", "שְׂעוֹרִים", "וּפַת", "כּוּסְמִין", "אֵינוֹ", "חַיָיב", "אֶלָּא", "אַחַת."]) ∧
    ((overlays i true ≠ overlays i false ↔ i = true) ∧ liabilities false 3 = 1) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.OneOathOrAnEnumeration
