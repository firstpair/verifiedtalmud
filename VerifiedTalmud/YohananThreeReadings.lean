import VerifiedTalmud.Catalog
/-! 1:9:2. Count the explicit opening formula, distinguishing it from the final reference back to the third interpretation. The land gloss concludes the paragraph after the three initial readings. The lemma itself does not recur there. -/
namespace Talmud.YohananThreeReadings
open Catalog

def words : List String := ["הלכה:", "אֵין", "מַשְׂכִּירִין", "לָהֶן", "בָּתִּים", "כול׳.", "רִבִּי", "זְעִירָה", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה", "רִבִּי", "אָבָּא", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "לֹא", "תְחָנֵּם", "לֹא", "תִתֵּן", "לָהֶם", "חֵן.", "לֹא", "תְחָנֵּם", "לֹא", "תִתֵּן", "לָהֶם", "מַתְּנַת", "חִנָּם.", "לֹא", "תְחָנֵּם", "לֹא", "תִתֵּן", "לָהֶם", "חֲנָיָיה", "בָאָרֶץ.", "וְהָתַנִּינָן.", "רִבִּי", "יוֹסֵי", "אוֹמֵר.", "אַף", "בְּאֶרֶץ", "יִשְׂרָאֵל", "מַשְׂכִּירִין", "לָהֶן", "בָּתִּים.", "בַּיִת", "אֵין", "מָצוּי", "לְהִתְבָּרֵךְ", "מִתּוֹכוֹ", "שָׂדֶה", "מָצוּי", "לְהִתְבָּרֵךְ", "מִתּוֹכוֹ.", "הוֹרֵי", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "שֶׁאָסוּר", "לְהַשְׂכִּיר", "לָהֶן", "קְבוּרָה", "בְאֶרֶץ", "יִשְׂרָאֵל", "עַל", "שֵׁם", "לֹא", "תִתֵּן", "לָהֶם", "חֲנָיָיה", "בָאָרֶץ."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 20).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 10).take 3 = ["יוֹסֵי", "בֶּן", "חֲנִינָה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 20).take 6 = ["לֹא", "תְחָנֵּם", "לֹא", "תִתֵּן", "לָהֶם", "חֵן."] ∧
     (words.drop 26).take 7 = ["לֹא", "תְחָנֵּם", "לֹא", "תִתֵּן", "לָהֶם", "מַתְּנַת", "חִנָּם."] ∧
     (words.drop 33).take 7 = ["לֹא", "תְחָנֵּם", "לֹא", "תִתֵּן", "לָהֶם", "חֲנָיָיה", "בָאָרֶץ."]) ∧
    (hits.length = 3 ∧ hits.headD 0 + 6 = hits[1]?.getD 0 ∧ hits[1]?.getD 0 + 7 = hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 44).take 6 = ["אַף", "בְּאֶרֶץ", "יִשְׂרָאֵל", "מַשְׂכִּירִין", "לָהֶן", "בָּתִּים."] ∧
     (words.drop 70).take 7 = ["עַל", "שֵׁם", "לֹא", "תִתֵּן", "לָהֶם", "חֲנָיָיה", "בָאָרֶץ."]) ∧
    (hits.getLast?.getD 0 < 44 ∧ 44 < 70 ∧ 70 + 7 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananThreeReadings
