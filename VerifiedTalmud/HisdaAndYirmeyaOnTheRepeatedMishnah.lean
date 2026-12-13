import VerifiedTalmud.Catalog
/-! 14:4:11. The punctuation after the fifth word differs. After removing vocalization and punctuation all ten words of the cited principle agree. The first quotation precedes Hisda’s question. Yirmeya’s objection repeats it, and only afterward does the transmitted reply distinguish that case. -/
namespace Talmud.HisdaAndYirmeyaOnTheRepeatedMishnah
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חֲנִינָה.", "מַתְנִיתָא", "אָמְרָה", "כֵן", "שֶׁאֵין", "מִתְרַפִּין", "מִשְּׁפִיכוּת", "דָּמִים.", "דְּתַנִּינָן", "תַּמָּן.", "יָצָא", "רוּבּוֹ", "אֵין", "נוֹגְעִין", "בּוֹ.", "שֶׁאֵין", "דּוֹחִין", "נֶפֶשׁ", "מִפְּנֵי", "נֶפֶשׁ.", "לֹא", "סוֹף", "דָּבָר", "בְּשֶׁאָמַר", "לוֹ.", "הֲרוֹג", "אֶת", "פְּלוֹנִי.", "אֶלָּא", "אֲפִילוּ", "חֲמוֹס", "אֶת", "פְּלוֹנִי.", "תַּנֵּי.", "גּוֹי", "בְיִשְׂרָאֵל", "אָסוּר.", "יִשְׂרָאֵל", "בְּגוֹי", "מוּתָּר.", "רַב", "חִסְדָּא", "בָעֵי.", "מָהוּ", "לְהַצִּיל", "נַפָשׁוֹ", "שֶׁלְגָּדוֹל", "בְּנַפְשׁוֹ", "שֶׁלְּקָטוֹן.", "הָתִיב", "רִבִּי", "יִרְמָיָה.", "וְלֹא", "מַתְנִיתָא", "הִיא.", "יָצָא", "רוּבּוֹ", "אֵין", "נוֹגְעִין", "בּוֹ", "שֶׁאֵין", "דּוֹחִין", "נֶפֶשׁ", "מִפְּנֵי", "נֶפֶשׁ.", "רִבִּי", "יוּסֵה", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רַב", "חִסְדָּא.", "שַׁנְיָיא", "הִיא", "תַּמָּן.", "שֶׁאֵין", "אַתְּ", "יוֹדֵעַ", "מִי", "הוֹרֵג", "אֶת", "מִי."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def first := ((words.drop 12).take 10).map letters
def reply := ((words.drop 57).take 10).map letters

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 42).take 2 = ["רַב", "חִסְדָּא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 52).take 2 = ["רִבִּי", "יִרְמָיָה."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 68).take 3 = ["יוּסֵה", "בֵּירִבִּי", "בּוּן"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 17).take 5 = ["שֶׁאֵין", "דּוֹחִין", "נֶפֶשׁ", "מִפְּנֵי", "נֶפֶשׁ."] ∧
     (words.drop 42).take 3 = ["רַב", "חִסְדָּא", "בָעֵי."] ∧
     (words.drop 51).take 3 = ["הָתִיב", "רִבִּי", "יִרְמָיָה."]) ∧
    (first = reply ∧ first.length = 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 10).take 2 = ["דְּתַנִּינָן", "תַּמָּן."] ∧
     (words.drop 42).take 3 = ["רַב", "חִסְדָּא", "בָעֵי."] ∧
     (words.drop 51).take 3 = ["הָתִיב", "רִבִּי", "יִרְמָיָה."] ∧
     (words.drop 74).take 3 = ["שַׁנְיָיא", "הִיא", "תַּמָּן."]) ∧
    (([10, 42, 51, 67, 74] : List Nat).Pairwise (· < ·)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HisdaAndYirmeyaOnTheRepeatedMishnah
