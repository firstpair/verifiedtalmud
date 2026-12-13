import VerifiedTalmud.Catalog
/-! 1:5:8. Rabbi Haggai transmits the dispute over the egg. Model crushing as incompatible with hatching and provisionally reject the two other suggested grounds. A viable case now requires both an intact egg and an independent ground. The closing proposal supplies another possible ground. Adding that ground changes the feasibility test precisely when the egg remains intact and neither of the previous two grounds has been accepted. -/
namespace Talmud.HaggaiAndThePossibilityOfHatching
open Catalog

def words : List String := ["אֱגוֹז", "שֶׁלְעָרְלָה", "שֶׁנְּטָעוֹ", "וְכֵן", "בֵּיצַת", "עֲבוֹדָה", "זָרָה", "שֶׁנַּעֲשָׂה", "אֶפְרוֹחַ.", "רִבִּי", "חַגַּיי", "בְשֵׁם", "רִבִּי", "יֹאשִׁיָּה", "אִיתְפַּלְּגוּן", "חִזְקִיָּה", "וְכַהֲנָא.", "כַּהֲנָא", "אָמַר", "מוּתֶּרֶת", "חִזְקִיָּה", "אָמַר", "אָסוּר.", "עַל", "דַּעְתֵּיהּ", "דְּחִזְקִיָּה", "אֵין", "אֶפְשַׁר", "לְבֵיצַת", "עֲבוֹדָה", "זָרָה", "שֶׁנַּעֲשֵׂית", "אֶפְרוֹחַ.", "מַה", "נָן", "קַיָימִין.", "אִם", "בְּשֶׁפָּחְסָהּ", "אֵין", "כָּאן", "אֶפְרוֹחַ", "אִם", "בְּשֶׁהִכְנִיסָהּ", "לִפְנִימָה", "מִן", "הַקַּנְקֵילִין", "אִתָא", "חֲמִי", "וְאִלּוּ", "הִשְתַּחֲוֶוה", "לָהּ", "לֹא", "אָסְרָהּ", "מִפְּנֵי", "שֶׁהִכְנִיסָהּ", "לִפְנִים", "מִן", "הַקַּנְקֵילִין", "אָסְרָהּ.", "אָמַר", "רִבִּי", "יוּדָן", "אָבוֹי", "דְּרִבִּי", "מַתַּנְיָה", "תִּפְתָּר", "שֶׁגָּדַר", "בָּהּ", "עֲבוֹדָה", "זָרָה."]

def qualifies (crushed worship moved other : Bool) := (!crushed && (worship || moved || other))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 9).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 12).take 2 = ["רִבִּי", "יֹאשִׁיָּה"]) else
  false

theorem textualCase (c g : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 36).take 5 = ["אִם", "בְּשֶׁפָּחְסָהּ", "אֵין", "כָּאן", "אֶפְרוֹחַ"] ∧
     (words.drop 41).take 5 = ["אִם", "בְּשֶׁהִכְנִיסָהּ", "לִפְנִימָה", "מִן", "הַקַּנְקֵילִין"] ∧
     (words.drop 48).take 5 = ["וְאִלּוּ", "הִשְתַּחֲוֶוה", "לָהּ", "לֹא", "אָסְרָהּ"]) ∧
    (qualifies c false false g = true ↔ c = false ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

theorem consequence (c w m : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 26).take 7 = ["אֵין", "אֶפְשַׁר", "לְבֵיצַת", "עֲבוֹדָה", "זָרָה", "שֶׁנַּעֲשֵׂית", "אֶפְרוֹחַ."] ∧
     (words.drop 65).take 5 = ["תִּפְתָּר", "שֶׁגָּדַר", "בָּהּ", "עֲבוֹדָה", "זָרָה."]) ∧
    (qualifies c w m true ≠ qualifies c w m false ↔ c = false ∧ w = false ∧ m = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> cases m <;> decide

end Talmud.HaggaiAndThePossibilityOfHatching
