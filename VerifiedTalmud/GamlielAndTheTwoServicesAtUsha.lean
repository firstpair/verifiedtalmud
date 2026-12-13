import VerifiedTalmud.Catalog
/-! 3:1:5. Each comparison follows a different reported service. Rabban Shimon ben Gamliel’s full name occurs twice and the sequence alternates strictly between reports and comments. The interpretation assigning the events to different years follows both comparisons with Yavneh. The final challenge comes after the year interpretation and again specifies two days. -/
namespace Talmud.GamlielAndTheTwoServicesAtUsha
open Catalog

def words : List String := ["וּכְשֶׁקִּידְּשׁוּ", "אֶת", "הַשָּׁנָה", "בְאוּשָׁא", "בַּיּוֹם", "הָרִאשׁוֹן", "עָבַר", "רִבִּי", "יִשְׁמָעֵאל", "בְּנוֹ", "שֶׁלְרִבִּי", "יוֹחָנָן", "בֶּן", "בְּרוֹקָה.", "אוֹמֵר", "כְדִבְרֵי", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "לֹא", "הָיִינוּ", "נוֹהֲגִין", "כֵּן", "בְּיַבְנֶה.", "בַּיּוֹם", "הַשֵּׁינִי", "עָבַר", "רִבִּי", "חֲנִינָה", "בְּנוֹ", "שֶׁלְרִבִּי", "יוֹסֵי", "הַגָּלִילִי", "וְאָמַר", "כְּדִבְרֵי", "רִבִּי", "עֲקִיבָה.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "כֵּן", "הָיִינוּ", "נוֹהֲגִין", "בְּיַבְנֶה.", "וְהָא", "תַנֵּי.", "קִידְּשׁוּהוּ", "בָרִאשׁוֹן", "ובַשֵּׁינִי.", "רִבִּי", "זְעוּרָה", "בְשֵׁם", "רַב", "חִסְדַּא.", "אוֹתָהּ", "הַשָּׁנָה", "נִתְקַלְקְלָה.", "מָהוּ", "בָרִאשׁוֹן", "מָהוּ", "בַשֵּׁינִי.", "רִבִּי", "בָּא", "בְשֵׁם", "רַב.", "שָׁנָה", "רִאשׁוֹנָה", "וְשָׁנָה", "הַשְּׁנִיָיה.", "וְהָא", "תַנֵּי.", "בַּיּוֹם", "הָרִאשׁוֹן", "וּבַיּוֹם", "הַשֵּׁינִי."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def opinion := [15, 40]
def comments := (List.range words.length).filter fun i => ((words.drop i).take 4).map letters == ((words.drop 21).take 4).map letters

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 16).take 4 = ["רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי."]) else
  if p = «rabbi-akiva» then decide ((words.drop 41).take 2 = ["רִבִּי", "עֲקִיבָה."]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 21).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  if p = «rav-chisda» then decide ((words.drop 60).take 2 = ["רַב", "חִסְדַּא."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 15).take 5 = ["כְדִבְרֵי", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי."] ∧
     (words.drop 25).take 5 = ["לֹא", "הָיִינוּ", "נוֹהֲגִין", "כֵּן", "בְּיַבְנֶה."] ∧
     (words.drop 40).take 3 = ["כְּדִבְרֵי", "רִבִּי", "עֲקִיבָה."] ∧
     (words.drop 48).take 4 = ["כֵּן", "הָיִינוּ", "נוֹהֲגִין", "בְּיַבְנֶה."]) ∧
    (comments.length = 2 ∧ ((opinion.zip comments).flatMap fun p => [p.1,p.2]).Pairwise (· < ·)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 4).take 2 = ["בַּיּוֹם", "הָרִאשׁוֹן"] ∧
     (words.drop 30).take 2 = ["בַּיּוֹם", "הַשֵּׁינִי"] ∧
     (words.drop 73).take 4 = ["שָׁנָה", "רִאשׁוֹנָה", "וְשָׁנָה", "הַשְּׁנִיָיה."] ∧
     (words.drop 79).take 4 = ["בַּיּוֹם", "הָרִאשׁוֹן", "וּבַיּוֹם", "הַשֵּׁינִי."]) ∧
    (let y := 73; (comments.filter (· < y)).length = 2 ∧ y+5 = 79-1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GamlielAndTheTwoServicesAtUsha
