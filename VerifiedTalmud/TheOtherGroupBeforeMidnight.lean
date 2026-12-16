import VerifiedTalmud.Catalog
/-! 10:7:2. In the imagined case the group in question lost attention before midnight. The two proposed explanations therefore predict different results. Among the two proposals only the lapse of attention explains the restriction before midnight. -/
namespace Talmud.TheOtherGroupBeforeMidnight
open Catalog

def words : List String := ["הלכה:", "לָמָּה.", "מִפְּנֵי", "הִסִּיעַ", "דַּעַת", "אוֹ", "מִשֵּׁם", "שֶׁעָבַר", "עָלָיו", "חַצּוֹת.", "הַגַּע", "עַצְמָךְ", "שֶׁיֵּשׁ", "שָׁם", "חֲבוּרָה", "אֲחֶרֶת.", "הֲרֵי", "לֹא", "עָבַר", "חַצּוֹת.", "הֲוֵי.", "לֵית", "טַעֲמָא", "דָא", "אֶלָּא", "מִפְּנֵי", "הִסִּיעַ", "דַּעַת."]

abbrev predicts412 (attentionTheory lapse midnight : Bool) := if attentionTheory then lapse else midnight

theorem textualCase  :
    ((words.drop 10).take 10 = ["הַגַּע", "עַצְמָךְ", "שֶׁיֵּשׁ", "שָׁם", "חֲבוּרָה", "אֲחֶרֶת.", "הֲרֵי", "לֹא", "עָבַר", "חַצּוֹת."]) ∧
    (predicts412 true true false ≠ predicts412 false true false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 21).take 7 = ["לֵית", "טַעֲמָא", "דָא", "אֶלָּא", "מִפְּנֵי", "הִסִּיעַ", "דַּעַת."]) ∧
    (predicts412 a true false = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheOtherGroupBeforeMidnight
