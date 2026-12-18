import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 10:1:11. Number the two days 1 and 2. Rabban Shimon ben Gamliel rejects the first day’s order and approves the second. Count the first and the second day once each. -/
namespace Talmud.UshaTwoDays
open Catalog

def words : List String := ["וּכְשֶׁקִּידְּשׁוּ", "אֶת", "הַשָּׁנָה", "בְּאוּשָׁא", "בַּיּוֹם", "הָרִאשׁוֹן", "עָמַד", "רִבִּי", "יִשְׁמָעֵאל", "בְנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה", "אָמַר", "כְּדִבְרֵי", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "לֹא", "הָיִינוּ", "נוֹהֲגִין", "כֵּן", "בְּיַבְנֶה.", "בַּיּוֹם", "הַשֵׁינִי", "עָבַר", "רִבִּי", "חֲנַנְיָה", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי.", "אָמַר", "כְדִבְרֵי", "רִבִּי", "עֲקִיבָה.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "כֵּן", "הָיִינוּ", "נוֹהֲגִין", "בְּיַבְנֶה.", "וְהָתַנֵּי", "קִידְּשׁוּהוּ", "בָרִאשׁוֹן", "וּבַשֵּׁינִי.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רַב", "חִסְדָּא", "אוֹתָהּ", "הַשָּׁנָה", "נִתְקַלְקְלָה", "מַה", "בֵּין", "הָרִאשׁוֹן", "וּמַה", "בֵין", "הַשֵּׁינִי.", "רִבִּי", "בָּא", "בְשֵׁם", "רַב", "שָׁנָה", "רִאשׁוֹנָה", "וְשָׁנָה", "שְׁנִיָיה.", "וְהָתַנֵּי", "יוֹם", "הָרִאשׁוֹן", "יוֹם", "הַשֵּׁינִי."]

abbrev yavnePractice (day : Nat) : Bool := day == 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 8).take 7 = ["יִשְׁמָעֵאל", "בְנוֹ", "שֶׁל", "רִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה"]) else
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 18).take 3 = ["יוֹחָנָן", "בֶּן", "נוּרִי."]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 23).take 3 = ["שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «rabbi-hananya-b-rabbi-yosei-hagelili» then decide ((words.drop 35).take 6 = ["חֲנַנְיָה", "בְּנוֹ", "שֶׁל", "רִבִּי", "יוֹסֵי", "הַגָּלִילִי."]) else
  if p = «rabbi-akiva» then decide ((words.drop 44).take 1 = ["עֲקִיבָה."]) else
  if p = «rav-zera» then decide ((words.drop 59).take 1 = ["זְעִירָא"]) else
  if p = «rav-chisda» then decide ((words.drop 62).take 1 = ["חִסְדָּא"]) else
  if p = «rav» then decide ((words.drop 74).take 3 = ["בְשֵׁם", "רַב", "שָׁנָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 72).take 2 = ["רִבִּי", "בָּא"]) else
  false

theorem textualCase  :
    (participant «rabbi-abba» = true) ∧
    ((inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-hananya-b-rabbi-yosei-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 5 = ["לֹא", "הָיִינוּ", "נוֹהֲגִין", "כֵּן", "בְּיַבְנֶה."] ∧
     (words.drop 50).take 4 = ["כֵּן", "הָיִינוּ", "נוֹהֲגִין", "בְּיַבְנֶה."]) ∧
    (yavnePractice 1 = false ∧ yavnePractice 2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (participant «rabbi-abba» = true) ∧
    ((inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabbi-hananya-b-rabbi-yosei-hagelili» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav» = true ∧
     (words.drop 55).take 3 = ["קִידְּשׁוּהוּ", "בָרִאשׁוֹן", "וּבַשֵּׁינִי."]) ∧
    (a = 1 → b = 1 → a + b = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.UshaTwoDays
