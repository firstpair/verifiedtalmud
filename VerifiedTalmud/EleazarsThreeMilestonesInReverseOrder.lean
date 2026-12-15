import VerifiedTalmud.Catalog
/-! 1:2:14. Keep the person concerned distinct from the interpreter. Number arrival, ordination and participation in intercalation by the reported sequence of attainment. -/
namespace Talmud.EleazarsThreeMilestonesInReverseOrder
open Catalog

def words : List String := ["וְרֵישׁ", "לָקִישׁ", "מַקְפִּיד", "עַל", "הָדָא", "מִילְּתָא.", "חָשַׁשׁ", "עַל", "מַה", "דָמַר", "רִבִּי", "לָעְזָר.", "דָּמַר", "רִבִּי", "לָעְזָר.", "וְהָיְתָה", "יָדִי", "עַל", "הַנְּבִיאִים", "הַחֹזִים", "שָׁוְא", "בְּסוֹד", "עַמִּי", "לֹא", "יִהְיוּ", "זֶה", "עִיבּוּר", "וּבִכְתָב", "בֵּית", "יִשְׂרָאֵל", "לֹא", "יִכָּתֵבוּ", "זֶה", "הַמִּינּוּי.", "וְאֶל", "אַדְמַת", "יִשְׂרָאֵל", "לֹא", "יָבוֹאוּ", "זֶה", "אֶרֶץ", "יִשְׂרָאֵל.", "רִבִּי", "לָעְזָר", "כַּד", "סְלַק", "הָכָא", "אֲמַר.", "הָא", "גַבַּיי", "חָדָא.", "כַּד", "מְנוּנֵיהּ", "אֲמַר.", "הָא", "גַבַּיי", "תְּרֵי.", "כַּד", "עָאַל", "לְעִיבּוּרָא", "אֲמַר.", "הָא", "גַבַּיי", "תְּלָת."]

abbrev exposition := ([3,2,1] : List Nat)
abbrev achieved := ([1,2,3] : List Nat)
abbrev account := («rabbi-shimon-b-lakish», «rabbi-elazar-b-pedat»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["וְרֵישׁ", "לָקִישׁ"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 2 = ["רִבִּי", "לָעְזָר."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 6 = ["וְרֵישׁ", "לָקִישׁ", "מַקְפִּיד", "עַל", "הָדָא", "מִילְּתָא."] ∧
     (words.drop 6).take 6 = ["חָשַׁשׁ", "עַל", "מַה", "דָמַר", "רִבִּי", "לָעְזָר."]) ∧
    (account = («rabbi-shimon-b-lakish», «rabbi-elazar-b-pedat») ∧ «rabbi-shimon-b-lakish» ≠ «rabbi-elazar-b-pedat») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 25).take 2 = ["זֶה", "עִיבּוּר"] ∧
     (words.drop 32).take 2 = ["זֶה", "הַמִּינּוּי."] ∧
     (words.drop 39).take 3 = ["זֶה", "אֶרֶץ", "יִשְׂרָאֵל."] ∧
     (words.drop 48).take 3 = ["הָא", "גַבַּיי", "חָדָא."] ∧
     (words.drop 54).take 3 = ["הָא", "גַבַּיי", "תְּרֵי."] ∧
     (words.drop 61).take 3 = ["הָא", "גַבַּיי", "תְּלָת."]) ∧
    (exposition.reverse = achieved ∧ achieved.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EleazarsThreeMilestonesInReverseOrder
