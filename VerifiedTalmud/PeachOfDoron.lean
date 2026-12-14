import VerifiedTalmud.Catalog
/-! 7:3:7. The first visit brought one peach that fed the sages and their donkeys; on the second, two or three fitted in one hand. The numbers count peaches held in one hand. The flags record a fruitful land and the wickedness of its inhabitants; the verse joins the two. -/
namespace Talmud.PeachOfDoron
open Catalog

def words : List String := ["דֵּלֹמָא", "רִבִּי", "אַבָּהוּ", "וְרִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָא", "וְרִבִי", "שִמְעוֹן", "בֶּן", "לָקִישׁ", "עָבְרוּ", "עַל", "כֶּרֶם", "דּוֹרוֹן", "אַפִּיק", "לוֹן", "אָרִיסָא", "חָדָא", "פֶּרְסִיקָא", "אָכְלוּן", "אִינּוּן", "וְחַמְרֵיהוּן", "וְאַיַיתְּרוּן.", "וְשַׁעֲרוּנָהּ", "כְּהָדִין", "לָפִּיסָא", "דִכְפַר", "חֲנַנְיַה", "מַחֲזִיק", "סְאָה", "שֶׁל", "עֲדָשִׁים.", "בָּתַר", "יוֹמִין", "עָבְרוּן", "תַּמָּן", "אַפִּיק", "לוֹן", "תְּרֵי", "תְּלָת", "לְגַוְא", "יָדֵיהּ.", "אָמְרוּ", "לֵיהּ", "מִן", "הַהוּא", "אִילָנָא", "אֲנָן", "בְּעֵיי", "אֵמַר", "לוֹן", "מִינֵיהּ", "אִינּוּן.", "וְקָרוּן", "עֲלוֹי", "אֶרֶץ", "פְּרִי", "לִמְלֵחָה", "מֵרָעַת", "יוֹשְׁבֵי", "בָהּ."]

abbrev laidWaste (fruitful wickedDwellers : Bool) := fruitful && wickedDwellers

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 4).take 3 = ["יוֹסֵי", "בֶּן", "חֲנִינָא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 3 = ["שִמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase (earlier later : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 37).take 5 = ["אַפִּיק", "לוֹן", "תְּרֵי", "תְּלָת", "לְגַוְא"]) ∧
    (earlier = 1 → 2 ≤ later → later ≤ 3 → earlier < later ∧ later ≤ 3 * earlier) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (f w : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 56).take 5 = ["אֶרֶץ", "פְּרִי", "לִמְלֵחָה", "מֵרָעַת", "יוֹשְׁבֵי"]) ∧
    (laidWaste f w = true ↔ f = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

end Talmud.PeachOfDoron
