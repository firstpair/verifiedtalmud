import VerifiedTalmud.Catalog
/-! 4:1:4. “Even partially his wife”: if he warned her while betrothed, then married her and she secluded herself, he makes her drink on that warning. The first flag says he warned her earlier, the second that he wed her and she was then secluded. The asker, רבי יודה, is left unnamed: in this Amoraic question the catalog cannot tell which Rabbi Yehuda is meant. If the yavam warned her but died before wedding her, she falls to the next brother through the first husband, not through the one who warned. The first flag says the warner wed her, the second that she fell from him. -/
namespace Talmud.JealousyWarningBeforeWedding
open Catalog

def words : List String := ["רִבִּי", "יוּדָה", "בָּעֵי.", "כְּמָה", "דְּתֵימַר", "תַּמָּן.", "וְקִנֵּא", "אֶת", "אִשְׁתּוֹ.", "וְקִינֵּא", "אֶת", "אִשְׁתּוֹ.", "אֲפִילוּ", "מִקְצַת", "אִשְׁתּוֹ.", "וְדִכְוָותָהּ", "תַּחַת", "אִישֵׁךְ.", "אֲפִילוּ", "מִקְצַת", "אִישֵׁךְ.", "הֵיךְ", "עֲבִידָה.", "קִינֵּא", "לָהּ", "עוֹדָהּ", "אֲרוּסָה", "וּכְנָסָהּ", "וְנִסְתְּרָה.", "מַשְׁקֶה", "אוֹתָהּ", "עַל", "קִינּוּיוֹ.", "קִינֵּא", "לָהּ", "עוֹדָהּ", "שׁוֹמֶרֶת", "יָבָם", "וּכְנָסָהּ", "וְנִסְתְּרָה.", "מַשְׁקֶה", "אוֹתָהּ", "עַל", "קִינּוּיוֹ.", "קִינֵּא", "לָהּ", "עוֹדָהּ", "אֲרוּסָה", "וּכְנָסָהּ", "וְנִסְתְּרָה", "וְיָדַע", "בָּהּ.", "תֵּצֵא", "בִּכְתוּבָּתָהּ.", "וְאִם", "לָאו", "תֵצֵא", "בְּלֹא", "כְתוּבָּה.", "[קִינֵּא", "לָהּ", "עוֹדָהּ", "שׁוֹמֶרֶת", "יָבָם", "וּכְנָסָהּ", "וְנִסְתְּרָה", "וְיָידַע", "בָּהּ.", "תֵּצֵא", "בִּכְתוּבָּה.", "וְאִם", "לָאו", "תֵצֵא", "בְּלֹא", "כְתוּבָּה.]", "קִינֵּא", "לָהּ", "בַּעֲלָהּ", "וּמֵת", "וְנָפְלָה", "לִפְנֵי", "הַיָּבָם", "וּכְנָסָהּ", "וְנִסְתְּרָה.", "מַשְׁקֶה", "אוֹתָהּ", "עַל", "קִינּוּיוֹ.", "לֹא", "קִינֵּא", "לָהּ", "בַּעֲלָהּ", "וָמֵת", "וְנָפְלָה", "לִפְנֵי", "הַיָּבָם", "וְקִינֵּא", "לָהּ", "וְלֹא", "הַסְפִּיק", "לִכְנוֹס", "עַד", "שֶׁמֵּת", "וְנָפְלָה", "לִפְנֵי", "אָחִיו.", "אֵינוֹ", "מַשְׁקֶה", "אוֹתָהּ.", "שֶׁלֹּא", "נָפְלָה", "לוֹ", "אֶלָּא", "מַחְמַת", "אָחִיו", "הָרִאשׁוֹן.", "אֲבָל", "אִם", "קִינֵּא", "לָהּ", "הַיָּבָם", "וּכְנָסָהּ", "וָמֵת", "וְנָפְלָה", "לִפְנֵי", "הַיָּבָם", "וּכְנָסָהּ", "וְנִסְתְּרָה.", "מַשְׁקֶה", "אוֹתָהּ", "עַל", "קִינּוּיוֹ."]

abbrev drinksOnWarning (warnedEarlier wedThenSecluded : Bool) : Bool := warnedEarlier && wedThenSecluded
abbrev warningCarries (warnerWedHer fellFromWarner : Bool) : Bool := warnerWedHer && fellFromWarner

theorem textualCase (w : Bool) :
    ((words.drop 23).take 10 = ["קִינֵּא", "לָהּ", "עוֹדָהּ", "אֲרוּסָה", "וּכְנָסָהּ", "וְנִסְתְּרָה.", "מַשְׁקֶה", "אוֹתָהּ", "עַל", "קִינּוּיוֹ."]) ∧
    (drinksOnWarning true true = true ∧ drinksOnWarning w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (f : Bool) :
    ((words.drop 109).take 7 = ["שֶׁלֹּא", "נָפְלָה", "לוֹ", "אֶלָּא", "מַחְמַת", "אָחִיו", "הָרִאשׁוֹן."]) ∧
    (warningCarries false f = false ∧ warningCarries true true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.JealousyWarningBeforeWedding
