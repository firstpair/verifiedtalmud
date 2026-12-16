import VerifiedTalmud.Catalog
/-! 1:3:1. Compare the two purchase paragraphs. Without a Temple the intentional cases separate into decay and burial in the hide. Restrict to these two purchase cases. Refund means returning the money to its place. Other impermissible expenditures in the closing rule have a separate remedy. -/
namespace Talmud.ProduceAndLivestockBoughtWithSecondTithe
open Catalog

def words : List String := ["משנה:", "הַלּוֹקֵחַ", "מַיִם", "וּמֶלַח", "וּפֵירוֹת", "הַמְחוּבָּרִים", "לְקַרְקַע", "אוֹ", "פֵּירוֹת", "שֶׁאֵינָן", "יְכוֹלִין", "לְהַגִּיעַ", "לִירוּשָׁלֵם", "לֹא", "קָנָה", "מַעֲשֵׂר.", "הַלּוֹקֵחַ", "פֵּירוֹת", "שׁוֹגֵג", "יַחְזְרוּ", "דָמִים", "לִמְקוֹמָן.", "מֵזִיד", "יַעֲלֶה", "וְיֵאָכְלוּ", "בַמָּקוֹם", "וְאִם", "אֵין", "מִקְדָּשׁ", "יִרְקָבוּ.", "הַלּוֹקִחַ", "בְּהֵמָה", "שׁוֹגֵג", "יַחְזְרוּ", "דָמֶיהָ", "לִמְקוֹמָהּ.", "מֵזִיד", "תַּעֲלֶה", "וְתֵאָכֵל", "בַּמָּקוֹם", "וְאִם", "אֵין", "מִקְדָּשׁ", "תִּיקָּבֵר", "עַל", "יְדֵי", "עוֹרָהּ.", "אֵין", "לוֹקְחִין", "עֲבָדִים", "וְקַרְקָעוֹת", "וּבְהֵמָה", "טְמֵיאָה", "מִדְּמֵי", "מַעֲשֵׂר", "שֵׁנִי", "וְאִם", "לָקַח", "יֹאכַל", "כְּנֶגְדָּן.", "אֵין", "מְבִיאִין", "קִינֵּי", "זָבִין", "וְקִינֵּי", "זָבוֹת", "וְקִינֵּי", "יוֹלְדוֹת", "מִדְּמֵי", "מַעֲשֵׂר", "שֵׁנִי", "וְאִם", "מֵבִיא", "יֹאכַל", "כְּנֶגְדָּן.", "זֶה", "הַכְּלָל", "כָּל", "שֶׁהוּא", "חוּץ", "לָאֲכִילָה", "וּלְשְׁתִיָיה", "וּלְסִיכָה", "מִדְּמֵי", "מַעֲשֵׂר", "שֵׁנִי", "יֹאכַל", "כְּנֶגְדּוֹ."]

inductive Remedy1099 where
  | refund | consume | decay | bury
  deriving DecidableEq
open Remedy1099
def remedy1099 (intent temple animal : Bool) := if !intent then refund else if temple then consume else if animal then bury else decay

theorem textualCase (i t : Bool) :
    ((words.drop 16).take 14 = ["הַלּוֹקֵחַ", "פֵּירוֹת", "שׁוֹגֵג", "יַחְזְרוּ", "דָמִים", "לִמְקוֹמָן.", "מֵזִיד", "יַעֲלֶה", "וְיֵאָכְלוּ", "בַמָּקוֹם", "וְאִם", "אֵין", "מִקְדָּשׁ", "יִרְקָבוּ."] ∧
     (words.drop 30).take 17 = ["הַלּוֹקִחַ", "בְּהֵמָה", "שׁוֹגֵג", "יַחְזְרוּ", "דָמֶיהָ", "לִמְקוֹמָהּ.", "מֵזִיד", "תַּעֲלֶה", "וְתֵאָכֵל", "בַּמָּקוֹם", "וְאִם", "אֵין", "מִקְדָּשׁ", "תִּיקָּבֵר", "עַל", "יְדֵי", "עוֹרָהּ."]) ∧
    (remedy1099 i t true ≠ remedy1099 i t false ↔ i = true ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases t <;> decide

theorem consequence (i a : Bool) :
    ((words.drop 16).take 6 = ["הַלּוֹקֵחַ", "פֵּירוֹת", "שׁוֹגֵג", "יַחְזְרוּ", "דָמִים", "לִמְקוֹמָן."] ∧
     (words.drop 30).take 6 = ["הַלּוֹקִחַ", "בְּהֵמָה", "שׁוֹגֵג", "יַחְזְרוּ", "דָמֶיהָ", "לִמְקוֹמָהּ."]) ∧
    (remedy1099 i false a = refund ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

end Talmud.ProduceAndLivestockBoughtWithSecondTithe
