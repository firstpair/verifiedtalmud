import VerifiedTalmud.Catalog
/-! 11:5:2. Express the Israelite’s share in hundredths. Count the two cases once each. -/
namespace Talmud.PartnerInTheSlave
open Catalog

def words : List String := ["הלכה:", "מְנַיִין", "לְפָרָתוֹ", "שֶׁל", "כֹּהֵן", "שֶׁהָיְתָה", "שׁוּמָה", "אֶצֶל", "יִשְׂרָאֵל", "שֶׁאֵינָהּ", "מַאֲכִילָהּ", "בִּתְרוּמָה.", "תַּלְמוּד", "לוֹמַר", "וְכֹהֵן", "כִּי", "יִקְנֶה", "נֶפֶשׁ", "קִנְיַין", "כַּסְפּוֹ", "וגו׳.", "יָכוֹל", "לֹא", "יַאֲכִילֶנָּהּ", "בְּכַרְשִׁינִין.", "תַּלְמוּד", "לוֹמַר", "הֵם.", "אִית", "תַּנָּיֵי", "תַנֵּי", "יָכוֹל", "לֹא", "תֹאכַל", "בְּכַרְשִׁינִין", "וּבְתִלְתָּן.", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "יִרְמְיָה", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "לֵית", "כָּאן", "תִּלְתָּן.", "תִּלְתָּן", "דְּבַר", "תּוֹרָה.", "לֹא", "כֵן", "תַּנֵּי", "מְנַיִין", "לְכֹהֵן", "שֶׁקָּנָה", "עֶבֶד", "וּלְיִשְׂרָאֵל", "בּוֹ", "שׁוּתָפוּת", "אֲפִילוּ", "אֶחָד", "מִמֵּאָה", "בּוֹ", "שֶׁאֵינוֹ", "מַאֲכִילוֹ", "בִתְרוּמָה.", "תַּלְמוּד", "לוֹמַר", "וְכֹהֵן", "כִּי", "יִקְנֶה.", "תַּנֵּי", "בַּר", "קַפָּרָא", "אֶחָד", "זוֹ", "וְאֶחָד", "זוֹ", "לֹא", "תֹאכַל", "בִּתְרוּמָה."]

abbrev eatsTeruma (israelShare : Nat) : Bool := israelShare == 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 44).take 1 = ["יוֹחָנָן"]) else
  if p = «bar-kappara» then decide ((words.drop 74).take 2 = ["בַּר", "קַפָּרָא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 39).take 1 = ["יִרְמְיָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 61).take 7 = ["אֲפִילוּ", "אֶחָד", "מִמֵּאָה", "בּוֹ", "שֶׁאֵינוֹ", "מַאֲכִילוֹ", "בִתְרוּמָה."]) ∧
    (eatsTeruma 1 = false ∧ eatsTeruma 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 76).take 7 = ["אֶחָד", "זוֹ", "וְאֶחָד", "זוֹ", "לֹא", "תֹאכַל", "בִּתְרוּמָה."]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PartnerInTheSlave
