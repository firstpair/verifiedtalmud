import VerifiedTalmud.Catalog
/-! 5:3:6–7. The flags record whether the ruling follows the House of Shammai, for whom a plough animal sold in the Sabbatical year is presumed bought for ploughing, and whether the ox gores. Rav follows the House of Shammai and calls the sale an error; Shmuel follows the House of Hillel, so the seller may say he sold it for slaughter. The number measures how closely the owner is tied to the use: two for a free loan, one for a rental; three would be needed to oblige him to object. A free loan does not oblige him, so all the more a rental does not. -/
namespace Talmud.OxSoldThenFoundGoring
open Catalog

def paragraph6 : List String := ["רַב", "כְּבֵית", "שַׁמַּי.", "וּשְׁמוּאֵל", "כְּבֵית", "הִלֵּל.", "רַב", "כְּבֵית", "שַׁמַּי", "וַאֲפִילוּ", "יִסְבּוֹר", "כְּבֵית", "הִלֵּל", "לֵית", "אוֹרְחָהּ", "מַשְׁהָתָהּ", "תַּלְתִּין", "יוֹמִין", "וְיַתִּין", "תְּלָתְתֵי", "יוֹמַיָּא", "לֹא", "מֶקַח", "טָעוּת", "הוּא.", "וּשְׁמוּאֵל", "כְּבֵית", "הִלֵּל", "וַאֲפִילוּ", "יִסְבּוֹר", "כְּבֵית", "שַׁמַּי", "לֵית", "אוֹרְחָהּ", "דְּבַר", "נַשָּׁא", "מֵיכוֹס", "תּוֹרָא", "רַדִּיָא."]
def paragraph7 : List String := ["רִבִּי", "אָחָא", "רִבִּי", "תַּנְחוּם", "בַּר", "חִיָיא", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "הִשְׁאִיל", "לוֹ", "סְאָתוֹ", "וּבָא", "וּמְצָאוֹ", "מוֹדֵד", "בָּהּ", "אֵינוֹ", "זָקוּק", "לוֹ", "כָּל", "שֶׁכֵּן", "בְּמַשְׂכִּירָהּ", "לוֹ."]

def words : List String := paragraph6 ++ paragraph7
abbrev voids (followsShammai gores : Bool) := followsShammai && gores
abbrev link (gratis : Bool) : Nat := if gratis then 2 else 1
abbrev mustSpeak (strength : Nat) : Bool := decide (3 ≤ strength)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["רַב", "כְּבֵית", "שַׁמַּי."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 3).take 3 = ["וּשְׁמוּאֵל", "כְּבֵית", "הִלֵּל."]) else
  if p = «rav-aha» then decide ((words.drop 39).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-tanchum-b-chiya» then decide ((words.drop 41).take 4 = ["רִבִּי", "תַּנְחוּם", "בַּר", "חִיָיא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 46).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-aha» = true ∧
     inPassage «rabbi-tanchum-b-chiya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["רַב", "כְּבֵית", "שַׁמַּי.", "וּשְׁמוּאֵל", "כְּבֵית", "הִלֵּל."]) ∧
    (voids true g = g ∧ voids false g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-aha» = true ∧
     inPassage «rabbi-tanchum-b-chiya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 14 = ["הִשְׁאִיל", "לוֹ", "סְאָתוֹ", "וּבָא", "וּמְצָאוֹ", "מוֹדֵד", "בָּהּ", "אֵינוֹ", "זָקוּק", "לוֹ", "כָּל", "שֶׁכֵּן", "בְּמַשְׂכִּירָהּ", "לוֹ."]) ∧
    (link false < link true ∧ mustSpeak (link true) = false ∧ mustSpeak (link false) = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxSoldThenFoundGoring
