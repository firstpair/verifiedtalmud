import VerifiedTalmud.Catalog
/-! 1:2:5. The flags mark two pickings, each before dark. What the Jew picked before dark belongs to the old year, what the Gentile picked after dark to the new; two pickings on the same side of nightfall may be tithed together. The flags are as above. Pickings from different years are tithed each by itself. -/
namespace Talmud.PickedBeforeAndAfterDark
open Catalog

def words : List String := ["כֵּיצַד", "לִירָקוֹת.", "לָקָט", "מִמֶּנּוּ", "יִשְׂרָאֵל", "עֶרֶב", "רֹאשׁ", "הַשָּׁנָה", "עַד", "שֶׁלֹּא", "חֲשֵׁיכָה", "וְגוֹי", "מִשֶּׁחֲשֵׁיכָה.", "מְעַשֵּׂר", "מִזֶּה", "בִפְנֵי", "עַצְמוּ", "[וּמִזֶּה", "בִפְנֵי", "עַצְמוֹ]."]

abbrev yearOf (beforeDark : Bool) : Nat := if beforeDark then 0 else 1
abbrev titheTogether (first second : Bool) : Bool := yearOf first == yearOf second

theorem textualCase (b : Bool) :
    ((words.drop 2).take 11 = ["לָקָט", "מִמֶּנּוּ", "יִשְׂרָאֵל", "עֶרֶב", "רֹאשׁ", "הַשָּׁנָה", "עַד", "שֶׁלֹּא", "חֲשֵׁיכָה", "וְגוֹי", "מִשֶּׁחֲשֵׁיכָה."]) ∧
    (titheTogether true true = true ∧ titheTogether b b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 13).take 4 = ["מְעַשֵּׂר", "מִזֶּה", "בִפְנֵי", "עַצְמוּ"]) ∧
    (titheTogether true false = false ∧ titheTogether b (!b) = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PickedBeforeAndAfterDark
