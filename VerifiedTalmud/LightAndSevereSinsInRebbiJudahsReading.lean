import VerifiedTalmud.Catalog
/-! 8:6:2–3. For the remaining transgressions of the Torah, light and severe, intentional and unintentional, the scapegoat atones; the goat brought inside atones for the Sanctuary. The flag marks the inner goat. Rebbi Jehudah (רבי יודה, the Tanna rabbi-yehudah-b-ilai): light sins whether intentional or not, and severe ones whether known or not. The flags mark a light sin and intent; in his reading both are covered. -/
namespace Talmud.LightAndSevereSinsInRebbiJudahsReading
open Catalog

def paragraph2 : List String := ["הלכה:", "תַּמָּן", "תַּנִּינָן.", "וְעַל", "זְדוֹן", "מִקְדָּשׁ", "וָקֳדָשָׁיו.", "שָׂעִיר", "הַנַּעֲשֶׂה", "בִפְנִים", "וְיוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר.", "וְעַל", "שְׁאָר", "עֲבֵירוֹת", "שֶׁבַּתּוֹרָה.", "קַלּוֹת", "וַחֲמוּרוֹת", "זְדוֹנוֹת", "וּשְׁגָגוֹת", "[הוֹדַע", "וְלֹא", "הוֹדַע", "עֲשֵׂה", "וְלֹא", "תַעֲשֶׂה", "כְּרִיתוֹת", "וּמִיתַת", "בֵּית", "דִּין.", "שָׂעִיר", "הַמִּשְׁתַּלֵּחַ", "מְכַפֵּר.]"]
def paragraph3 : List String := ["לֹא", "הִיא", "קַלּוֹת", "עֲשֵׂה", "וְלֹא", "תַעֲשֶׂה.", "לֹא", "הִיא", "חֲמוּרוֹת", "כְּרִיתוֹת", "וּמִיתוֹת", "בֵּית", "דִּין.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "כֵּינִי", "מַתְנִיתָא.", "הַקַּלּוֹת", "וְהַחֲמוּרוֹת.", "אוֹתָן", "הַקַּלּוֹת", "בֵּין", "שֶׁעֲשָׂאָן", "בְּזָדוֹן", "בֵּין", "שֶׁלֹּא", "עֲשָׂאָן", "בְּזָדוֹן.", "אוֹתָן", "הַחֲמוּרוֹת", "בֵּין", "שֶׁנִּתְוַודָּע", "לוֹ", "בָהֶן", "בֵּין", "שֶׁלֹּא", "נִתְוַודָּע", "לֹו", "בָהֶן.", "אֵילּוּ", "הֵן", "הַקַּלּוֹת.", "עֲשֵׂה", "וְלֹא", "תַעֲשֶׂה.", "אֵילּוּ", "הֵן", "הַחֲמוּרוֹת.", "כְּרִיתוֹת", "וּמִיתוֹת", "בֵּית", "דִּין.", "כְּשֵׁם", "שֶׁהַשָּׂעִיר", "הַנַּעֲשֶׂה", "בִפְנִים", "מְכַפֵּר", "עַל", "הַזְּדוֹנוֹת", "וְתוֹלֶה", "עַל", "הַשְׁגָגוֹת", "בְּדָבָר", "שֶׁיֵּשׁ", "בּוֹ", "חִיוּב", "קָרְבָּן.", "אַף", "שָׂעִיר", "הַמִּשְׁתַּלֵּחַ", "כֵּן", "מְכַפֵּר."]

def words : List String := paragraph2 ++ paragraph3
abbrev atones (light intentional : Bool) (p : Person) : Bool := if p = «rabbi-yehudah-b-ilai» then true else light && !intentional
abbrev scapegoat (inside : Bool) : Bool := !inside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 47).take 2 = ["רִבִּי", "יוּדָה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 8 = ["וְעַל", "שְׁאָר", "עֲבֵירוֹת", "שֶׁבַּתּוֹרָה.", "קַלּוֹת", "וַחֲמוּרוֹת", "זְדוֹנוֹת", "וּשְׁגָגוֹת"]) ∧
    (scapegoat i = !i ∧ scapegoat false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (l i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 7 = ["רִבִּי", "יוּדָה", "אוֹמֵר.", "כֵּינִי", "מַתְנִיתָא.", "הַקַּלּוֹת", "וְהַחֲמוּרוֹת."]) ∧
    (atones l i «rabbi-yehudah-b-ilai» = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

end Talmud.LightAndSevereSinsInRebbiJudahsReading
