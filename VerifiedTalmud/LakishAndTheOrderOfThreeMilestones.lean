import VerifiedTalmud.Catalog
/-! 2:5:5. Index the three subjects in the order council, appointment, land. The exclusions are in increasing textual order, but the three events corresponding to them are in decreasing order. The placement of the two triples is checked on the paragraph. Use indices zero through two in the stated order and compare with the reversed list of milestones. Only the middle subject, appointment, remains at its original position. -/
namespace Talmud.LakishAndTheOrderOfThreeMilestones
open Catalog

def words : List String := ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "מַקְפִּד", "עַל", "הָדָא", "מִילְּתָא.", "חָשַׁשׁ", "לָהִיא", "דְאָמַר", "רִבִּי", "לָ‍עְזָר.", "דְּאָמַר", "רִבִּי", "לָ‍עְזָר.", "וְהָיְתָה", "יָדִי", "עַל", "הַנְּבִיאִים", "הַ‍חוֹזִים", "שָׁוְא", "וְהַקֹּוֹסְמִים", "כָּזָב", "בְּסוֹד", "עַמִּי", "לֹא", "יִהְיוּ.", "זֶה", "סוֹד", "הָעִיבּוּר.", "וּבִכְתָב", "בֵּ‍ית", "יִשְׂרָאֵל", "לֹא", "יִכָּתֵבוּ.", "זֶה", "הַמִּינּוּי.", "וְאֶל", "אַדְמַת", "יִשְׂרָאֵל", "לֹא", "יָבוֹאוּ.", "זוֹ", "אֶרֶץ", "יִשְׂרָאֵל.", "וְאָמַר", "רִבִּי", "לָ‍עְזָר.", "כַּד", "סָ‍לְקִית", "לְהָכָא", "אָ‍מְרִית.", "הָא", "גַבִּי", "חָדָא.", "כַּד", "מְנוּנָנִי", "אָמְרִית", "הָא", "גַבִּי", "תַּרְתֵּיי.", "כַּד", "עָלִית", "לְעִיבּוּרָא", "אָ‍מְרִית.", "הָא", "תַלְתֵּיהוֹן", "גַבִּי."]

def exclusions := [28, 36, 43]
def gains := [49, 56, 62]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 4 = ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 28).take 3 = ["זֶה", "סוֹד", "הָעִיבּוּר."] ∧
     (words.drop 36).take 2 = ["זֶה", "הַמִּינּוּי."] ∧
     (words.drop 43).take 3 = ["זוֹ", "אֶרֶץ", "יִשְׂרָאֵל."] ∧
     (words.drop 56).take 2 = ["כַּד", "מְנוּנָנִי"] ∧
     (words.drop 62).take 3 = ["כַּד", "עָלִית", "לְעִיבּוּרָא"]) ∧
    (exclusions.Pairwise (· < ·) ∧ gains.reverse.Pairwise (· > ·) ∧ exclusions.getLast? ≠ gains.head?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 53).take 3 = ["הָא", "גַבִּי", "חָדָא."] ∧
     (words.drop 59).take 3 = ["הָא", "גַבִּי", "תַּרְתֵּיי."] ∧
     (words.drop 66).take 3 = ["הָא", "תַלְתֵּיהוֹן", "גַבִּי."]) ∧
    (([0,1,2].filter fun i => gains[i]? == gains.reverse[i]?) = [1]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LakishAndTheOrderOfThreeMilestones
