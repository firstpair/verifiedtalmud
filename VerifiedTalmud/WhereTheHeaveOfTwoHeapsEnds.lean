import VerifiedTalmud.Catalog
/-! 3:3:5. The first flag marks one declaration covering both heaps, the second the second heap. Rebbi Isaac bar Eleazar’s follow-up question is not modeled; he has no catalog entry and is not linked. He declares the heave of this heap and that one to lie in this one: two heaps. -/
namespace Talmud.WhereTheHeaveOfTwoHeapsEnds
open Catalog

def words : List String := ["אָמַר", "תְּרוּמַת", "הַכְּרִי", "הַזֶּה", "וְזֶה", "בְזֶה.", "אָמַר", "רִבִּי", "יוֹחָנָן", "מָקוֹם", "שֶׁנִּסְתַּיְימָה", "תְרוּמָתוֹ", "שֶׁל", "רִאשׁוֹן", "שָׁם", "נִסְתַּיְּימָה", "תְרוּמָתוֹ", "שֶׁל", "שֵׁינִי.", "רִבִּי", "יִצְחָק", "בַּר", "לָעְזָר", "בָּעֵי", "סְאָה", "תְרוּמָה", "שֶׁנָּפְלָה", "לְתוֹךְ", "הַכְּרִי", "וְאָמַר", "תְּרוּמַת", "הַכְּרִי", "הַזֶּה", "בְּתוֹכוֹ", "מָקוֹם", "שֶׁנָּפְלָה", "אוֹתָהּ", "סְאָה", "שָׁם", "נִסְתַּיְימָה", "תְרוּמָה", "שֶׁל", "כְּרִי."]

abbrev endsTogether (oneDeclaration secondHeap : Bool) := oneDeclaration && secondHeap
abbrev heapsInOne (first second : Nat) : Nat := first + second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 4 = ["אָמַר", "רִבִּי", "יוֹחָנָן", "מָקוֹם"]) else
  false

theorem textualCase (h d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 10 = ["מָקוֹם", "שֶׁנִּסְתַּיְימָה", "תְרוּמָתוֹ", "שֶׁל", "רִאשׁוֹן", "שָׁם", "נִסְתַּיְּימָה", "תְרוּמָתוֹ", "שֶׁל", "שֵׁינִי."]) ∧
    (endsTogether true true = true ∧ endsTogether false h = false ∧ endsTogether d false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 6 = ["אָמַר", "תְּרוּמַת", "הַכְּרִי", "הַזֶּה", "וְזֶה", "בְזֶה."]) ∧
    (a = 1 → b = 1 → heapsInOne a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold heapsInOne
  omega

end Talmud.WhereTheHeaveOfTwoHeapsEnds
