import VerifiedTalmud.Catalog
/-! 4:3:6. Compare letter sequences in the citation and its written reading. The alignment concerns only the two spellings here. -/
namespace Talmud.SarongaSpelling
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "אַבָּהוּ.", "לְךָ", "לִישׁוּעָתָה", "לָּנוּ.", "לְךָ", "יוֹדִיָיה.", "דָּרַשׁ", "רִבִּי", "בָּא", "סָרוֹנְגִיָיה.", "וְהוֹשִׁיעַ", "יְי", "אֶת", "אָהֳלֵי", "יְהוּדָה", "בָּרִאשׁוֹנָה.", "וְהוֹשַׁע", "כְּתִיב.", "דָּרַשׁ", "רִבִּי", "זִיבַיי.", "כִּי", "עַתָּה", "תֵצְאִי", "מִקִּירְיָה", "וְשָׁכַנְתְּ", "בַּשָּׂדֶה.", "וּשְׁכִינָתִי", "בַשָּׂדֶה.", "חֲנַנְיָה", "בֶּן", "אֲחִי", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר.", "אָנֹכִי", "יְי", "אֱלֹהֶיךָ", "אֲשֶׁר", "הוֹצֵאתִיךָ", "מֵאֶרֶץ", "מִצְרַיִם.", "הוּצֵאתְךָ", "כָּתַב."]

def cited := ['ו','ה','ו','ש','י','ע']
def written := ['ו','ה','ו','ש','ע']
def omitAt (n : Nat) := cited.take n ++ cited.drop (n + 1)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-from-saronga» then decide ((words.drop 9).take 3 = ["רִבִּי", "בָּא", "סָרוֹנְגִיָיה."]) else
  false

theorem difference  :
    (inPassage «rebbi-abba-from-saronga» = true ∧
     (words.drop 12).take 6 = ["וְהוֹשִׁיעַ", "יְי", "אֶת", "אָהֳלֵי", "יְהוּדָה", "בָּרִאשׁוֹנָה."] ∧
     (words.drop 18).take 2 = ["וְהוֹשַׁע", "כְּתִיב."]) ∧
    (cited.length = written.length + 1 ∧ omitAt 4 = written ∧ cited[4]? = some 'י') := by
  refine ⟨by decide, ?_⟩
  decide

theorem unique  :
    (inPassage «rebbi-abba-from-saronga» = true ∧
     (words.drop 18).take 2 = ["וְהוֹשַׁע", "כְּתִיב."]) ∧
    ((List.range cited.length).filter (fun i => decide (omitAt i = written)) = [4]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SarongaSpelling
