import VerifiedTalmud.Catalog
/-! 7:2:6–7. Count the two explanations that follow. A true flag marks olives hidden in the tree. Rabbi Abbahu first reports a term in the name of Rabbi Shimon ben Lakish. -/
namespace Talmud.HiddenOlivesLeft
open Catalog

def paragraph6 : List String := ["כָּל", "זְמָן", "שֶׁיֵּשׁ", "לוֹ", "תַחְתָּיו", "יֵשׁ", "לוֹ", "בְרֹאשׁוֹ.", "פָּתַר", "לָהּ", "תְּרֵין", "פִּיתְרִין.", "כָּל", "זְמָן", "שֶׁיֵּשׁ", "לוֹ", "תַחְתָּיו", "יֵשׁ", "לוֹ", "בְרֹאשׁוֹ", "קוֹדֶם", "לָכֵן", "אַף", "עַל", "פִּי", "שֶׁאֵין", "לוֹ", "תַחְתָּיו", "יֵשׁ", "לוֹ", "בְרֹאשׁוֹ.", "פָּתַר", "חוֹרָן", "כָּל", "זְמָן", "שֶׁיֵּשׁ", "לוֹ", "תַחְתָּיו", "אֵין", "לוֹ", "בְרֹאשׁוֹ", "הִילְכָא", "הַמַּחְבָּא", "אַף", "עַל", "פִּי", "שֶׁאֵין", "לוֹ", "בְרֹאשׁוֹ", "יֵשׁ", "לוֹ", "תַחְתָּיו."]
def paragraph7 : List String := ["תַּנִּי", "מִשּׁוּם", "בֵּית", "שַׁמַּאי", "מִשֶׁיַּנִּיחַ", "אֶת", "הַכָּרְכַּר", "וּגְמָרוֹ", "הֲרֵי", "זֶה", "יֵשׁ", "לוֹ", "בְרֹאשׁוֹ.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בַּר", "כַּדָּה.", "אָמַר", "רִבִּי", "אָבָּהוּ", "שֶׁהוּא", "מְשַׁיֵיר", "אֶת", "הַמַּחְבּוּיִין.", "וּדְעוּ", "וּרְאוּ", "מִכָּל", "הַמַּחֲבוֹאִים", "אֲשֶׁר", "יִתְחַבֵּא", "שָׁם."]

def words : List String := paragraph6 ++ paragraph7
abbrev leftForPoor (hidden : Bool) := hidden

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 66).take 1 = ["אַבָּהוּ"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 69).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 8).take 3 = ["פָּתַר", "לָהּ", "תְּרֵין"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (h : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 77).take 3 = ["שֶׁהוּא", "מְשַׁיֵיר", "אֶת"]) ∧
    (leftForPoor h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HiddenOlivesLeft
