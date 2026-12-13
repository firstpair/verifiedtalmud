import VerifiedTalmud.Catalog
/-! 5:4:9. In the reading associated with Aaron and Rabbi Yishmael, counting one annual act separately for each of two sources would exceed the stated single act. With one per series only a single series can satisfy the count. If both sets of seven are counted with a common part, an overall count of seven forces all seven to coincide. With no common part the count is fourteen. -/
namespace Talmud.OneAnnualAtonement
open Catalog

def words : List String := ["מְנַיִין", "שֶׁהוּא", "זָקוּק", "לְהֶעָרוֹת.", "תַּלְמוּד", "לוֹמַר", "וְנָתַן", "מִדַּם", "הַפָּר", "וּמִדַּם", "הַשָּׂעִיר.", "בִּזְמַן", "שֶׁהֵן", "מְעוּרָבִין.", "יָכוֹל", "מִזֶּה", "בִפְנֵי", "עַצְמוֹ", "וּמִזֶּה", "בִפְנֵי", "עַצְמוֹ.", "תַּלְמוּד", "לוֹמַר", "וְכִפֶּר", "אַהֲרֹן", "עַל", "קַרְנֹתָיו", "אַחַת", "בַּשָּׁנָה.", "אַחַת", "בַּשָּׁנָה", "הוּא", "מְכַפֵּר.", "וְאֵינוֹ", "מְכַפֵּר", "שְׁתַּיִם", "בַּשָּׁנָה.", "אוֹ", "נֵימַר.", "דַּם", "הַפָּר", "אַחַת", "בַּשָּׁנָה.", "לֹא", "שְׁתַּיִם", "בַּשָּׁנָה.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "מִדַּם", "חַטַּאת", "הַכִּפּוּרִים", "אַחַת", "בַּשָּׁנָה", "יְכַפֵּר", "עָלָיו", "לְדֹרֹתֵיכֶם.", "אַחַת", "בַּשָּׁנָה", "הוּא", "מְכַפֵּר.", "וְאֵינוֹ", "מְכַפֵּר", "שְׁתַּיִם", "בַּשָּׁנָה.", "הַכֹּל", "מוֹדִין", "בְּשֶׁבַע", "הַזָּאוֹת", "שֶׁלְּמַטָּן", "שֶׁהוּא", "צָרִיךְ", "לְהֶעָרוֹת.", "דִּכְתִיב", "[שֶׁבַע]", "וָלֹא", "אַרְבַּע", "עֶשְׂרֵה."]

def separateCount (perSeries series : Nat) := perSeries * series

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 24).take 1 = ["אַהֲרֹן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 47).take 2 = ["רִבִּי", "יִשְׁמָעֵאל."]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «aaron» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 23).take 6 = ["וְכִפֶּר", "אַהֲרֹן", "עַל", "קַרְנֹתָיו", "אַחַת", "בַּשָּׁנָה."] ∧
     (words.drop 46).take 3 = ["תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל."] ∧
     (words.drop 29).take 8 = ["אַחַת", "בַּשָּׁנָה", "הוּא", "מְכַפֵּר.", "וְאֵינוֹ", "מְכַפֵּר", "שְׁתַּיִם", "בַּשָּׁנָה."]) ∧
    (separateCount 1 k = 1 ↔ k = 1) := by
  refine ⟨by decide, ?_⟩
  unfold separateCount
  omega

theorem consequence (u shared : Nat) :
    (inPassage «aaron» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 65).take 8 = ["הַכֹּל", "מוֹדִין", "בְּשֶׁבַע", "הַזָּאוֹת", "שֶׁלְּמַטָּן", "שֶׁהוּא", "צָרִיךְ", "לְהֶעָרוֹת."] ∧
     (words.drop 73).take 5 = ["דִּכְתִיב", "[שֶׁבַע]", "וָלֹא", "אַרְבַּע", "עֶשְׂרֵה."]) ∧
    (u + shared = 7+7 → ((u = 7 ↔ shared = 7) ∧ (shared = 0 → u = 14))) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneAnnualAtonement
