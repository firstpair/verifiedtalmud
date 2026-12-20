import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.TheHareInTheBabylonianList
import VerifiedTalmud.TheTwoYohanansAtBetSherai
/-! 1:2:30. Compare the two four-word names here and in Jerusalem Terumot 8:3:29. Ignore vowels and punctuation. The father’s name ends in he here and aleph there. The authority followed at Usha has exactly the letters of the visitor’s name in Terumot. Compare two consecutive days of one year with the reading of two years reported in Rav’s name. Represent each occasion by year and day within the comparison. Only the day reading varies the second coordinate. -/
namespace Talmud.TheTwoYohanansAtUsha
open Catalog

def words : List String := ["וּכְשֶׁקִּידְּשׁוּ", "אֶת", "הַשָּׁנָה", "בְאוּשָׁא", "בַּיּוֹם", "הָרִאשׁוֹן", "עָבַר", "רִבִּי", "יִשְׁמָעֵאל", "בֶּן", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה", "וְאָמַר", "כְדִבְרֵי", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "לֹא", "הָיִינוּ", "נוֹהֲגִין", "כֵּן", "בְּיַבְנֶה.", "בַּיּוֹם", "הַשֵּׁינִי", "עָבַר", "רִבִּי", "חֲנַנְיָה", "בֶּן", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי", "וְאָמַר", "כְּרִבִּי", "עֲקִיבָה.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "כָּךְ", "הָיִינוּ", "נוֹהֲגִין", "בְּיַבְנֶה.", "וְהָתַנֵּי.", "קִידְּשׁוּהוּ", "בָרִאשׁוֹן", "ובַשֵּׁינִי.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "חִסְדַּאי.", "אוֹתָהּ", "הַשָּׁנָה", "נִתְקַלְקְלָה.", "מָהוּ", "בָרִאשׁוֹן", "וּמָהוּ", "בַשֵּׁינִי.", "רַבָּא", "בְשֵׁם", "רַב.", "שָׁנָה", "א׳", "וְשָׁנָה", "ב׳.", "וְהָתַנֵּי", "קִידְּשׁוּהוּ", "בַיּוֹם", "הָרִאשׁוֹן", "וּבַיּוֹם", "הַשֵּׁינִי."]


open TheHareInTheBabylonianList
def father := (words.drop 10).take 4
def authority := (words.drop 16).take 4
def beforeLast (s : List String) := (letters s).dropLast
def pair (twoYears : Bool) : (Nat × Nat) × (Nat × Nat) :=
  if twoYears then ((1,1),(2,1)) else ((1,1),(1,2))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 7).take 2 = ["רִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 9).take 5 = ["בֶּן", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 15).take 5 = ["כְדִבְרֵי", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי."]) else
  if p = «rav-abba-intercalation» then decide ((words.drop 67).take 2 = ["רַבָּא", "בְשֵׁם"]) else
  if p = «rav» then decide ((words.drop 69).take 2 = ["רַב.", "שָׁנָה"]) else
  false

theorem fatherAndAuthority :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 6).take 14 = ["עָבַר", "רִבִּי", "יִשְׁמָעֵאל", "בֶּן", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה", "וְאָמַר", "כְדִבְרֵי", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי."]) ∧
    (beforeLast father = beforeLast TheTwoYohanansAtBetSherai.father ∧ (letters father).getLast? = some 'ה' ∧ (letters TheTwoYohanansAtBetSherai.father).getLast? = some 'א' ∧ letters authority = letters TheTwoYohanansAtBetSherai.visitor ∧ letters father ≠ letters authority) := by
  refine ⟨by decide, ?_⟩
  decide

theorem firstAndSecond (years : Bool) :
    (inPassage «rav-abba-intercalation» = true ∧
     inPassage «rav» = true ∧
     (words.drop 63).take 17 = ["מָהוּ", "בָרִאשׁוֹן", "וּמָהוּ", "בַשֵּׁינִי.", "רַבָּא", "בְשֵׁם", "רַב.", "שָׁנָה", "א׳", "וְשָׁנָה", "ב׳.", "וְהָתַנֵּי", "קִידְּשׁוּהוּ", "בַיּוֹם", "הָרִאשׁוֹן", "וּבַיּוֹם", "הַשֵּׁינִי."]) ∧
    (((pair years).1.2 ≠ (pair years).2.2 ↔ years = false) ∧ ((pair years).1.1 ≠ (pair years).2.1 ↔ years = true)) := by
  refine ⟨by decide, ?_⟩
  cases years <;> decide

end Talmud.TheTwoYohanansAtUsha
