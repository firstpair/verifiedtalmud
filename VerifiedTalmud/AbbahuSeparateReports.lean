import VerifiedTalmud.Catalog
/-! 2:1:7–8. Rabbi Abbahu distinguishes the two attributions. The ordered pair of authorities has no repeated member. Remove the authority challenged at the start. Exactly the first of the two reported teachers remains. -/
namespace Talmud.AbbahuSeparateReports
open Catalog

def paragraph7 : List String := ["מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן.", "מִמַּשְׁמַע", "שֶׁנֶּאֱמַר", "סָקוֹל", "יִסָּקֵל", "הַשּׁוֹר.", "וְכִי", "אֵין", "אָנוּ", "יוֹדְעִין", "שֶׁבְּשָׂרוֹ", "אָסוּר", "בַּאֲכִילָה.", "מַה", "תַלְמוּד", "לוֹמַר", "לֹא", "יֵאָכֵל", "אֶת", "בְּשָׂרוֹ.", "בָּא", "לְהוֹדִיעֲךָ.", "שֶׁכְּשֵׁם", "שֶׁהוּא", "אָסוּר", "בַּאֲכִילָה", "כָּךְ", "הוּא", "אָסוּר", "בַּהֲנָיָיה.", "מַה", "עֲבַד", "לָהּ", "רִבִּי", "יוֹחָנָן.", "פָּתַר", "לָהּ", "בְּשֶׁקָּדְמוּ", "הַבְּעָלִים", "וּשְׁחָטוּהוּ", "עַד", "שֶׁלֹּא", "נִגְמַר", "דִּינוֹ."]
def paragraph8 : List String := ["רִבִּי", "זְעִירָא", "בְעָא", "קוֹמֵי", "רִבִּי", "אַבָּהוּ.", "הָכָא", "תֵימַר", "הָכֵין", "וְהָכָא", "תֵימַר", "הָכֵין.", "אָמַר", "לֵיהּ.", "הָדָא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "וְהָדָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן."]

def words : List String := paragraph7 ++ paragraph8
def reports : List Person := [«rabbi-elazar-b-pedat», «rabbi-yochanan-b-napacha»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-abahu» then decide ((words.drop 52).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 64).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 62).take 8 = ["הָדָא", "בְשֵׁם", "רִבִּי", "לָעְזָר", "וְהָדָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) ∧
    (reports.Nodup ∧ reports.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 5 = ["מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן."] ∧
     (words.drop 66).take 4 = ["וְהָדָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) ∧
    (reports.erase «rabbi-yochanan-b-napacha» = [«rabbi-elazar-b-pedat»] ∧ reports.getLast? = some «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbahuSeparateReports
