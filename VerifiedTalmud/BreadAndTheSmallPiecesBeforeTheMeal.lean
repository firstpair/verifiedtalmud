import VerifiedTalmud.Catalog
/-! 6:5:1. The two explicit before-and-after cases concern wine and small pieces. Use the identity part of the relation for these two continuations. Among these three kinds the only stated cross-kind coverage goes from bread to pieces. Cooked food in the final school opinion lies outside this comparison. -/
namespace Talmud.BreadAndTheSmallPiecesBeforeTheMeal
open Catalog

def words : List String := ["משנה:", "בֵּירַךְ", "עַל", "הַיַּיִן", "שֶׁלִּפְנֵי", "הַמָּזוֹן", "פָּטַר", "אֶת", "הַיַּיִן", "שֶׁלְּאַחַר", "הַמָּזוֹן.", "בֵּירַךְ", "עַל", "הַפַּרְפֶּרֶת", "שֶׁלִּפְנֵי", "הַמָּזוֹן", "פָּטַר", "אֶת", "הַפַּרְפֶּרֶת", "שֶׁלְּאַחַר", "הַמָּזוֹן.", "בֵּירַךְ", "עַל", "הַפַּת", "פָּטַר", "אֶת", "הַפַּרְפֶּרֶת.", "בֵּירַךְ", "עַל", "הַפַּרְפֶּרֶת", "לֹא", "פָּטַר", "אֶת", "הַפַּת.", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "אַף", "לֹא", "מַעֲשֵׂה", "קְדֵירָה."]

inductive Food1020 where
  | wine | pieces | bread
  deriving DecidableEq
open Food1020
abbrev covers1020 (a b : Food1020) := a = b ∨ (a = bread ∧ b = pieces)

theorem textualCase  :
    ((words.drop 1).take 10 = ["בֵּירַךְ", "עַל", "הַיַּיִן", "שֶׁלִּפְנֵי", "הַמָּזוֹן", "פָּטַר", "אֶת", "הַיַּיִן", "שֶׁלְּאַחַר", "הַמָּזוֹן."] ∧
     (words.drop 11).take 10 = ["בֵּירַךְ", "עַל", "הַפַּרְפֶּרֶת", "שֶׁלִּפְנֵי", "הַמָּזוֹן", "פָּטַר", "אֶת", "הַפַּרְפֶּרֶת", "שֶׁלְּאַחַר", "הַמָּזוֹן."]) ∧
    (covers1020 wine wine ∧ covers1020 pieces pieces) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Food1020) :
    ((words.drop 21).take 6 = ["בֵּירַךְ", "עַל", "הַפַּת", "פָּטַר", "אֶת", "הַפַּרְפֶּרֶת."] ∧
     (words.drop 27).take 7 = ["בֵּירַךְ", "עַל", "הַפַּרְפֶּרֶת", "לֹא", "פָּטַר", "אֶת", "הַפַּת."]) ∧
    (covers1020 a b ∧ ¬ covers1020 b a ↔ a = bread ∧ b = pieces) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BreadAndTheSmallPiecesBeforeTheMeal
