import VerifiedTalmud.Catalog
/-! 3:1:5. Kind 2 is second tithe and 3 animal tithe; the flag marks produce already brought up. Because second tithe has specific rules of sale, the Hebrew says the swap is permitted. The English translation reverses permitted and forbidden in this sentence. Animal tithe has no rules of sale, so the Hebrew says forbidden; the paragraph then asks whether that is really clear. -/
namespace Talmud.SwappingSecondTitheBarrels
open Catalog

def words : List String := ["מִשֶּׁהֶעֱלָה", "אוֹתָן", "מַהוּ", "שֶׁיֹּאמַר", "לוֹ", "טוֹל", "חֶלְקָּךְ", "וַאֲנִי", "חֶלְקִי.", "מַהוּ", "שֶׁיֹּאמַר", "לוֹ", "טוֹל", "חָבִית", "שֶּׁלְיַיִן", "זוֹ", "וְאָנוּ", "אוֹכְלִין", "חָבִית", "שֶׁמֶן", "שֶׁיֵּשׁ", "לִי", "שָׁם.", "אַף", "בְּמַעֲשֵׂר", "בְּהֵמָה", "כֵן.", "מַעֲשֵׂר", "שֵׁינִי", "עַל", "יְדֵי", "שֶׁמְּכִירָתוֹ", "מְיוּחֶדֶת", "אַתְּ", "אָמַר", "מוּתָּר.", "מַעֲשֵׂר", "בְּהֵמָה", "עַל", "יְדֵי", "שֶׁאֵין", "מְכִירָתוֹ", "מְיוּחֶדֶת", "הֲרֵי", "אַתְּ", "אָמַר", "אָסוּר.", "לֵית", "פְּשִׁיטָא", "לָךְ", "דְּהִיא", "מוּתָּר.", "מַהוּ", "שֶׁיֹּאמַר", "לוֹ", "הַעַל", "בְּהֵמָה", "וְחַיָּה", "זוֹ", "וְאָנוּ", "אוֹכְלִם", "בְּשַׂר", "שְׁחוּטָה", "שֶׁיֵּשׁ", "לִי", "שָׁם."]

abbrev swapPermitted (kind : Nat) (afterTransport : Bool) : Bool := afterTransport && kind == 2

theorem textualCase  :
    ((words.drop 27).take 9 = ["מַעֲשֵׂר", "שֵׁינִי", "עַל", "יְדֵי", "שֶׁמְּכִירָתוֹ", "מְיוּחֶדֶת", "אַתְּ", "אָמַר", "מוּתָּר."]) ∧
    (swapPermitted 2 true = true ∧ swapPermitted 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 36).take 11 = ["מַעֲשֵׂר", "בְּהֵמָה", "עַל", "יְדֵי", "שֶׁאֵין", "מְכִירָתוֹ", "מְיוּחֶדֶת", "הֲרֵי", "אַתְּ", "אָמַר", "אָסוּר."]) ∧
    (swapPermitted 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SwappingSecondTitheBarrels
