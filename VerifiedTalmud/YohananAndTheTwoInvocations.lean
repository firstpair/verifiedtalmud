import VerifiedTalmud.Catalog
/-! 5:1:5. The two verses open with a common invocation. The first two words recur at exactly the two verse openings and the third word is already different. In this paragraph both teachings cite Rabbi Yoḥanan. The identical three words of attribution occur once before the first verse and once between the two verse openings. The second chain goes on to name the colleagues. -/
namespace Talmud.YohananAndTheTwoInvocations
open Catalog

def words : List String := ["רִבִּי", "חִזְקִיָּה", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "לְעוֹלָם", "אַל", "יְהֵא", "הַפָּסוּק", "הַזֶּה", "זָז", "מִתּוֹךְ", "פִּיךָ", "יי", "צְבָאוֹת", "עִמָּנוּ", "מִשְׂגַּב", "לָנוּ", "אֱלֹהֵי", "יַעֲקֹב", "סֶלָה.", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "אָבוּן", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וַחֲבֵרָיָיא", "יי", "צְבָאוֹת", "אַשְׁרֵי", "אָדָם", "בּוֹטֵחַ", "בָּךְ."]

def occurrences (i n : Nat) := (List.range words.length).filter fun j => (words.drop j).take n == (words.drop i).take n
def verse := 19
def other := 38

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 2).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 32).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «jacob» then decide ((words.drop 25).take 2 = ["יַעֲקֹב", "סֶלָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 19).take 8 = ["יי", "צְבָאוֹת", "עִמָּנוּ", "מִשְׂגַּב", "לָנוּ", "אֱלֹהֵי", "יַעֲקֹב", "סֶלָה."] ∧
     (words.drop 38).take 6 = ["יי", "צְבָאוֹת", "אַשְׁרֵי", "אָדָם", "בּוֹטֵחַ", "בָּךְ."]) ∧
    (occurrences verse 2 = [verse,other] ∧ occurrences verse 3 = [verse] ∧ words[verse+2]? ≠ words[other+2]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 2).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"] ∧
     (words.drop 8).take 4 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן", "לְעוֹלָם"] ∧
     (words.drop 34).take 4 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן", "וַחֲבֵרָיָיא"] ∧
     (words.drop 24).take 3 = ["אֱלֹהֵי", "יַעֲקֹב", "סֶלָה."]) ∧
    (let hits := occurrences 8 3; hits.length = 2 ∧ (hits.filter (· < verse)).length = 1 ∧ (hits.filter fun i => decide (verse < i ∧ i < other)).length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananAndTheTwoInvocations
