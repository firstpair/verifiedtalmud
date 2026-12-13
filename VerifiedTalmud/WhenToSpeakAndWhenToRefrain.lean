import VerifiedTalmud.Catalog
/-! 5:3:5. In Rabbi Yonatan’s formulation the speaker fulfills the instruction precisely when the choice to speak matches whether the advice will be followed. Any fixed choice between speaking and remaining silent succeeds in one setting and fails in the other. -/
namespace Talmud.WhenToSpeakAndWhenToRefrain
open Catalog

def words : List String := ["רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "יוֹנָתָן", "כְּשֵׁם", "שֶׁמִּצְוָה", "לוֹמַר", "עַל", "דָּבָר", "שֶׁהוּא", "נַעֲשֶׂה.", "כָּךְ", "מִצְוָה", "שֶׁלֹּא", "לוֹמַר", "עַל", "דָּבָר", "שֶׁאֵינוֹ", "נַעֲשֶׂה.", "אָמַר", "רִבִּי", "לָעְזָר", "כְּשֵׁם", "שֶׁאָסוּר", "לְטָהֵר", "אֶת", "הַטָּמֵא", "כָּךְ", "אָסוּר", "לְטַמֵּא", "אֶת", "הַטָּהוֹר.", "אָמַר", "רִבִּי", "אָבָּא", "בַּר", "יַעֲקֹב", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "אִם", "בָּאָת", "הֲלָכָה", "תַחַת", "יָדָךְ", "וְאֵי", "אַתָּה", "יוֹדֵעַ", "אִם", "לִתְלוֹת", "אִם", "לִשְׂרוֹף.", "לְעוֹלָם", "הֲוֵי", "רָץ", "אַחַר", "הַשְּׂרֵיפָה", "יוֹתֵר", "מִן", "הַתְּלִיָיה.", "שֶׁאֵין", "לְךָ", "חָבִיב", "בַּתּוֹרָה", "יוֹתֵר", "מִפָּרִים", "הַנִּשְׂרָפִים", "וּשְׂעִירִים", "הַנִּשְׂרָפִים", "וְהֵן", "בִּשְׂרֵיפָה.", "רִבִּי", "יוֹסֵי", "בָּעֵי", "דָּנִין", "דָּבָר", "שֶׁאֵין", "מִצְוָתוֹ", "לְכֵן", "מִדָּבָר", "שֶׁמִּצְוָתוֹ", "לְכֵן."]

def fulfills (heeded speak : Bool) := if heeded then speak else !speak

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹנָתָן"]) else
  false

theorem textualCase (h s : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 5).take 7 = ["כְּשֵׁם", "שֶׁמִּצְוָה", "לוֹמַר", "עַל", "דָּבָר", "שֶׁהוּא", "נַעֲשֶׂה."] ∧
     (words.drop 12).take 8 = ["כָּךְ", "מִצְוָה", "שֶׁלֹּא", "לוֹמַר", "עַל", "דָּבָר", "שֶׁאֵינוֹ", "נַעֲשֶׂה."]) ∧
    (fulfills h s = true ↔ s = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     (words.drop 5).take 7 = ["כְּשֵׁם", "שֶׁמִּצְוָה", "לוֹמַר", "עַל", "דָּבָר", "שֶׁהוּא", "נַעֲשֶׂה."] ∧
     (words.drop 12).take 8 = ["כָּךְ", "מִצְוָה", "שֶׁלֹּא", "לוֹמַר", "עַל", "דָּבָר", "שֶׁאֵינוֹ", "נַעֲשֶׂה."]) ∧
    (fulfills true s ≠ fulfills false s ∧ (fulfills true s || fulfills false s) = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WhenToSpeakAndWhenToRefrain
