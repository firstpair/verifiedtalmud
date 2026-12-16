import VerifiedTalmud.Catalog
/-! 6:6:1. Apply each of the four contrasts separately. The flags indicate presence of the two classes within the selected comparison. Distinguish the blemish from an internal defect and the three changes concerning the owners. The permission rationale is explicit for the latter three. -/
namespace Talmud.MixedIntentAndLatentDefects
open Catalog

def words : List String := ["משנה:", "שְׁחָטוֹ", "שֶׁלֹּא", "לְאוֹכְלָיו", "וְשֶׁלֹּא", "לִמְנוּיָיו", "לָעֲרֵלִים", "וְלַטְּמֵאִים", "חַיָיב.", "לְאוֹכְלָיו", "וְשֶׁלֹּא", "לְאוֹכְלָיו", "לִמְנוּיָיו", "וְשֶׁלֹּא", "לִמְנוּיָיו", "לַמּוּלִים", "וְלָעֲרֵלִים", "לַטְּהוֹרִים", "וְלַטְּמֵאִים", "פָּטוּר.", "שְׁחָטוֹ", "וְנִמְצָא", "בַעַל", "מוּם", "חַיָיב.", "שְׁחָטוֹ", "וְנִמְצָא", "טְרֵפָה", "בַסֵּתֶר", "פָּטור.", "שְׁחָטוֹ", "וְנוֹדַע", "שֶׁמָּשְׁכוּ", "הַבְּעָלִים", "אֶת", "יָדָן", "אוֹ", "שֶׁמֵּתוּ", "אוֹ", "שֶׁנִּיטְמְאוּ", "פָּטוּר", "מִפְּנֵי", "שֶׁשָּׁחַט", "בִּרְשׁוּת:"]

abbrev intent1156 (eligible excluded : Bool) := excluded && !eligible
inductive Discovery1156 where
  | blemish | latent | withdrawal | death | impurity
  deriving DecidableEq
open Discovery1156
def liable1156 : Discovery1156 → Bool
  | blemish => true
  | _ => false

theorem textualCase (e : Bool) :
    ((words.drop 1).take 8 = ["שְׁחָטוֹ", "שֶׁלֹּא", "לְאוֹכְלָיו", "וְשֶׁלֹּא", "לִמְנוּיָיו", "לָעֲרֵלִים", "וְלַטְּמֵאִים", "חַיָיב."] ∧
     (words.drop 9).take 11 = ["לְאוֹכְלָיו", "וְשֶׁלֹּא", "לְאוֹכְלָיו", "לִמְנוּיָיו", "וְשֶׁלֹּא", "לִמְנוּיָיו", "לַמּוּלִים", "וְלָעֲרֵלִים", "לַטְּהוֹרִים", "וְלַטְּמֵאִים", "פָּטוּר."]) ∧
    (intent1156 e true = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Discovery1156) :
    ((words.drop 20).take 10 = ["שְׁחָטוֹ", "וְנִמְצָא", "בַעַל", "מוּם", "חַיָיב.", "שְׁחָטוֹ", "וְנִמְצָא", "טְרֵפָה", "בַסֵּתֶר", "פָּטור."] ∧
     (words.drop 30).take 14 = ["שְׁחָטוֹ", "וְנוֹדַע", "שֶׁמָּשְׁכוּ", "הַבְּעָלִים", "אֶת", "יָדָן", "אוֹ", "שֶׁמֵּתוּ", "אוֹ", "שֶׁנִּיטְמְאוּ", "פָּטוּר", "מִפְּנֵי", "שֶׁשָּׁחַט", "בִּרְשׁוּת:"]) ∧
    (liable1156 d = true ↔ d = blemish) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.MixedIntentAndLatentDefects
