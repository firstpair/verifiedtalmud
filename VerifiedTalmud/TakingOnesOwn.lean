import VerifiedTalmud.Catalog
/-! 11:2:2. TEXT Ben Bag Bag’s warning and its stated reason. -/
namespace Talmud.TakingOnesOwn
open Catalog

def words : List String := ["הלכה:", "הַמַּכֶּה", "אָבִיו", "וְאִמּוֹ", "כול׳.", "אַזְהָרָה", "לַגְּנֵיבָה", "הָרִאשׁוֹנָה", "מְנַיִין.", "לֹא", "תִּגְנוֹב.", "אַזְהָרָה", "לַגְּנֵיבָה", "הַשְּׁנִיָיה", "מְנַיִין.", "וְלֹא", "תִּגְנוֹבוּ.", "לֹא", "תִּגְנוֹב", "עַל", "מְנָת", "לְמַקֵּט.", "לֹא", "תִּגְנוֹבוּ", "עַל", "מְנָת", "לְשַׁלֵּם", "תַּשְׁלוּמֵי", "כֶפֶל", "עַל", "מְנָת", "לְשַׁלֵּם", "תַּשְׁלוּמֵי", "אַרְבָּעָה", "וַחֲמִשָּׁה.", "בֶּן", "בַּגְבָּג", "אוֹמֵר.", "לֹא", "תִגְנֹב", "אֶת", "שֶׁלָּךְ", "מֵאַחַר", "הַגַּנָּב.", "שֶׁלֹּא", "תֵרָאֶה", "גוֹנֵב."]

def warning (p : Person) := p = «yochanan-ben-bag-bag» ∧ (words.drop 35).take 2 = ["בֶּן","בַּגְבָּג"]

theorem own : warning «yochanan-ben-bag-bag» ∧ (words.drop 38).take 6 =
    ["לֹא","תִגְנֹב","אֶת","שֶׁלָּךְ","מֵאַחַר","הַגַּנָּב."] := by unfold warning; decide

theorem reason : warning «yochanan-ben-bag-bag» ∧ words.drop 44 = ["שֶׁלֹּא","תֵרָאֶה","גוֹנֵב."] := by
  unfold warning; decide

end Talmud.TakingOnesOwn
