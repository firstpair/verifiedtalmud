import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5:6:3. The same seven-word statement follows both introductions. The comparison concerns the words attributed to the owner. The contrasting rulings precede Shmuel’s extension, and the attribution to Rabbi Yoḥanan comes later. -/
namespace Talmud.YohananCityFieldContrast
open Catalog

def words : List String := ["הָיָה", "עוֹמֵד", "בָּעִיר", "וְאוֹמֵר", "יוֹדֵעַ", "אֲנִי", "שֶׁהַפּוֹעֲלִין", "שְׁכֵיחִין", "עוֹמָרִין", "שֶׁבְּמָקוֹם", "פְּלוֹנִי", "וּשְׁכָחוּהוּ", "אֵינוֹ", "שִׁכְחָה.", "הָיָה", "עוֹמֵד", "בַּשָּׂדֶה", "וְאָמַר", "יוֹדֵעַ", "אֲנִי", "שֶׁהַפּוֹעֲלִין", "שְׁכֵיחִין", "עוֹמָרִין", "שֶׁבְּמָקוֹם", "פְּלוֹנִי", "הֲרֵי", "זוּ", "שִׁכְחָה", "שֶׁנֶּאֱמַר", "בַּשָּׂדֶה", "וְשָׁכַחְתָּ", "וְלֹא", "בָּעִיר", "וְשָׁכַחְתָּ.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "שְׁמוּאֵל", "אַף", "לְעִנְיָין", "מִצִיאָה", "כֵן.", "מַה", "נָן", "קַיָימִין", "אִם", "בְּיָכוֹל", "לִיגַּע", "בָּהֶן", "בְּתוֹךְ", "הָעִיר", "אֲפִילוּ", "בְּתוֹךְ", "שָׂדֵהוּ.", "רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וְהוּא", "שֶׁיָּכוֹל", "לִיגַּע", "בָּהֶן", "אֲפִילוּ", "בְּתוֹךְ", "שָׂדֵהוּ."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 4).take 7).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 37).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 62).take 1 = ["יוֹחָנָן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 34).take 3 = ["רִבִּי", "זְעִירָא", "בְשֵׁם"]) else
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 54).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "כַּהֲנָא"]) else
  if p = «rabbi-assi» then decide ((words.drop 58).take 3 = ["רִבִּי", "יָסָא", "בְשֵׁם"]) else
  false

theorem textualCase  :
    (participant «rav-zera» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «rabbi-assi» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 4 = ["הָיָה", "עוֹמֵד", "בָּעִיר", "וְאוֹמֵר"] ∧
     (words.drop 14).take 4 = ["הָיָה", "עוֹמֵד", "בַּשָּׂדֶה", "וְאָמַר"]) ∧
    (hits.length = 2 ∧ hits.headD 0 = 4 ∧ hits.getLast?.getD 0 = 14 + 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-zera» = true ∧
     participant «rebbi-abba-b-kahana» = true ∧
     participant «rabbi-assi» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 2 = ["אֵינוֹ", "שִׁכְחָה."] ∧
     (words.drop 25).take 3 = ["הֲרֵי", "זוּ", "שִׁכְחָה"] ∧
     (words.drop 37).take 5 = ["שְׁמוּאֵל", "אַף", "לְעִנְיָין", "מִצִיאָה", "כֵן."] ∧
     (words.drop 62).take 4 = ["יוֹחָנָן", "וְהוּא", "שֶׁיָּכוֹל", "לִיגַּע"]) ∧
    (hits.headD 0 < 12 ∧ 12 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 < 25 ∧ 25 < 37 ∧ 37 < 62)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananCityFieldContrast
