import VerifiedTalmud.Catalog
/-! 2:2:10. The five-word rule on emergence appears exactly twice. One occurrence introduces the principle and the other appears in the objection. Read most as strictly more than half of a measured whole. This checks the threshold in the quoted objection and leaves the question of danger unresolved. -/
namespace Talmud.MajorityEmergenceObjection
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חֲנִינָה.", "זֹאת", "אוֹמֶרֶת", "שֶׁאֵין", "מִתְרַפִּין", "מִשְּׁפִיכוּת", "דָּמִים.", "דְּתַנִּינָן", "תַּמָּן.", "יָצָא", "רוּבִּוֹ", "אֵין", "נוֹגְעִין", "בּוֹ", "כול׳.", "חַיישִׁינָן", "שֶׁלֹּא", "יָמוּת.", "וְאֵין", "דּוֹחִין", "נֶפֶשׁ", "מִפְּנֵי", "נֶפֶשׁ.", "לֹא", "סוֹף", "דָּבָר", "שֶׁאָמַר", "לוֹ.", "הֲרוֹג", "אֶת", "אִישׁ", "פְּלוֹנִי.", "אֶלָּא", "אָמַר", "לוֹ.", "חֲמוֹס", "אֶת", "אִישׁ", "פְּלוֹנִי.", "גּוֹי", "בְגוֹי", "גּוֹי", "בְיִשְׂרָאֵל", "חַיָיב.", "יִשְׂרָאֵל", "בְּגוֹי", "פָטוּר.", "רַב", "חִסְדָּא", "בָעֵי.", "מָהוּ", "לְהַצִּיל", "אֶת", "הַגָּדוֹל", "בְּנַפְשׁוֹ", "שֶׁלְּקָטוֹן.", "הָתִיב", "רִבִּי", "יִרְמָיָה.", "וְהָתְנָן.", "יָצָא", "רוּבּוֹ", "אֵין", "נוֹגְעִין", "בּוֹ", "שֶׁאֵין", "דּוֹחִין", "נֶפֶשׁ", "מִפְּנֵי", "נֶפֶשׁ.", "רִבִּי", "יוּסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "לֵוִי.", "שַׁנְיָיא", "הִיא", "תַּמָּן", "דְּלֹא", "נוֹדַע", "מִי", "הוֹרֵג", "אֶת", "מִי."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 11).take 5).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 49).take 2 = ["רַב", "חִסְדָּא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 59).take 2 = ["רִבִּי", "יִרְמָיָה."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 72).take 4 = ["רִבִּי", "יוּסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rabbi-levi» then decide ((words.drop 77).take 2 = ["רִבִּי", "לֵוִי."]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 11).take 5 = ["יָצָא", "רוּבִּוֹ", "אֵין", "נוֹגְעִין", "בּוֹ"] ∧
     (words.drop 49).take 3 = ["רַב", "חִסְדָּא", "בָעֵי."]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 49 ∧ 49 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n total : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 11).take 2 = ["יָצָא", "רוּבִּוֹ"] ∧
     (words.drop 67).take 5 = ["שֶׁאֵין", "דּוֹחִין", "נֶפֶשׁ", "מִפְּנֵי", "נֶפֶשׁ."] ∧
     (words.drop 82).take 6 = ["דְּלֹא", "נוֹדַע", "מִי", "הוֹרֵג", "אֶת", "מִי."]) ∧
    (n ≤ total → (total < 2*n ↔ total - n < n) ∧ (2*n = total → ¬ total - n < n)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MajorityEmergenceObjection
