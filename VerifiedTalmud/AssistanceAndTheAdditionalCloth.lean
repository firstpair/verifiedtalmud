import VerifiedTalmud.Catalog
/-! 2:1:1. Track assistance and actual preparation only. The Hebrew list includes החרשת, omitted in the aligned English. This implication concerns the listed cases alone. Count the two individually assigned cloths and a distinct optional third cloth in the practice described. -/
namespace Talmud.AssistanceAndTheAdditionalCloth
open Catalog

def words : List String := ["משנה:", "כָּל", "הַיָּד", "הַמַּרְבָּה", "לִבְדּוֹק", "בַּנָּשִׁים", "מְשׁוּבַּחַת", "וּבָאֲנָשִׁים", "תִּיקָּצֵץ.", "הַחֵרֶשֶׁת", "וְהַשּׁוֹטָה", "וְהַסּוֹמָה", "וְשֶׁנִּטְרְפָה", "דַּעְתָּהּ", "אִם", "יֵשׁ", "לָהֶן", "פִּיקְחוֹת", "מַתְקִינוֹת", "אוֹתָן", "וְאוֹכְלוֹת", "בַּתְּרוּמָה.", "דֶּרֶךְ", "בְּנוֹת", "יִשְׂרָאֵל", "מְשַׁמְּשׁוֹת", "בְּעִדִּים", "אֶחָד", "לוֹ", "וְאֶחָד", "לָהּ", "וְהַצְּנוּעוֹת", "מַתְקִינוֹת", "לָהֶן", "שְׁלִישִׁית", "אֶחָד", "לְהַתְקִין", "אֶת", "הַבַּיִת."]

abbrev allowed1138 (helper arranged : Bool) := helper && arranged
def cloths1138 (extra : Bool) := 1 + 1 + (if extra then 1 else 0)

theorem textualCase (h a : Bool) :
    ((words.drop 9).take 13 = ["הַחֵרֶשֶׁת", "וְהַשּׁוֹטָה", "וְהַסּוֹמָה", "וְשֶׁנִּטְרְפָה", "דַּעְתָּהּ", "אִם", "יֵשׁ", "לָהֶן", "פִּיקְחוֹת", "מַתְקִינוֹת", "אוֹתָן", "וְאוֹכְלוֹת", "בַּתְּרוּמָה."]) ∧
    (allowed1138 h a = true ↔ h = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases a <;> decide

theorem consequence (e : Bool) :
    ((words.drop 22).take 17 = ["דֶּרֶךְ", "בְּנוֹת", "יִשְׂרָאֵל", "מְשַׁמְּשׁוֹת", "בְּעִדִּים", "אֶחָד", "לוֹ", "וְאֶחָד", "לָהּ", "וְהַצְּנוּעוֹת", "מַתְקִינוֹת", "לָהֶן", "שְׁלִישִׁית", "אֶחָד", "לְהַתְקִין", "אֶת", "הַבַּיִת."]) ∧
    (cloths1138 e = 3 ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AssistanceAndTheAdditionalCloth
