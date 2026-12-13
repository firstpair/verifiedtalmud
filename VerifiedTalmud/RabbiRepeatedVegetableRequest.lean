import VerifiedTalmud.Catalog
/-! 6:4:3. The same six words are followed by different responses. The first describes meat and the second poultry. The next-day marker separates the requests. The question about the host’s conduct and the discussion of vegetables in border areas follow both. -/
namespace Talmud.RabbiRepeatedVegetableRequest
open Catalog

def words : List String := ["עוּלָּא", "בַּר", "יִשְׁמָעֵאל", "בְּשֵׁם", "רִבִּי", "חֲנִינָה.", "רִבִּי", "וְרִבִּי", "יוֹסֵי", "בַּר", "יְהוּדָה", "נַחְתוֹן", "לְעַכּוֹ.", "וְאִיתְקַבְּלוּן", "גַּבֵּי", "רִבִּי", "מָנָא.", "אָמַר", "לָהֶן", "רִבִּי", "עֲשֵׂה", "לָנוּ", "לֹפַּס", "אֶחָד", "שֶׁל", "יֶרֶק", "עֲבַד", "לֵיהּ", "קוּפָּד.", "לְמָחָר", "אָמַר", "לֵיהּ", "עֲשֵׂה", "לָנוּ", "לֹפַּס", "אֶחָד", "שֶׁל", "יֶרֶק", "עֲבַד", "לוֹן", "תַּרְנְגוֹלְתָא.", "אָמַר", "רִבִּי", "נִיכָּר", "הוּא", "זֶה", "שֶׁהוּא", "מִפֶּתַח", "שֶׁל", "[סָמָאֵל].", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹסֵי", "בֵּי", "רִבִּי", "יְהוּדָה", "אֲפִילוּ", "מִפֶּתַח", "שֶׁל", "[סָמָאֵל]", "אֵינוֹ.", "וְלָמָּה", "עֲבַד", "כֵּן", "דּוּ", "תַלְמִיד", "מִן", "תַּלְמִידוֹי", "דְּרִבִּי", "יוּדָה.", "דְּרִבִּי", "יוּדָה", "אָמַר", "הַיֶּרֶק", "אָסוּר", "בִּסְפָרֵי", "אֶרֶץ", "יִשְׂרָאֵל.", "כַּד", "אֲתָא", "לְגַבֵּהּ", "תַּנֵּי", "לֵהּ", "עוּבְדָא.", "אָמַר", "לֵיהּ", "צָרִיךְ", "הֲוֵיתָה", "עֲבִיד", "כְּוָותִין."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 20).take 6).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 4).take 1 = ["רִבִּי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 8).take 3 = ["יוֹסֵי", "בַּר", "יְהוּדָה"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 20).take 9 = ["עֲשֵׂה", "לָנוּ", "לֹפַּס", "אֶחָד", "שֶׁל", "יֶרֶק", "עֲבַד", "לֵיהּ", "קוּפָּד."] ∧
     (words.drop 32).take 9 = ["עֲשֵׂה", "לָנוּ", "לֹפַּס", "אֶחָד", "שֶׁל", "יֶרֶק", "עֲבַד", "לוֹן", "תַּרְנְגוֹלְתָא."]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 6 = 26 ∧ hits.getLast?.getD 0 + 6 = 38) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 29).take 3 = ["לְמָחָר", "אָמַר", "לֵיהּ"] ∧
     (words.drop 62).take 3 = ["וְלָמָּה", "עֲבַד", "כֵּן"] ∧
     (words.drop 74).take 5 = ["הַיֶּרֶק", "אָסוּר", "בִּסְפָרֵי", "אֶרֶץ", "יִשְׂרָאֵל."]) ∧
    (hits.headD 0 < 29 ∧ 29 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 < 62 ∧ 62 < 74) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiRepeatedVegetableRequest
