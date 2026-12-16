import VerifiedTalmud.Catalog
/-! 6:2:1. Assume a single shoe and an amulet. The two conditions are a foot wound and an expert source for the amulet. The second condition can keep the combined restriction in force independently. Restrict the test to the two specified items. -/
namespace Talmud.OneShoeAndAnUncertifiedAmulet
open Catalog

def words : List String := ["משנה:", "לֹא", "יֵצֵא", "הָאִישׁ", "בְּסַנְדָּל", "מְסוּמָּר", "וְלֹא", "בַיָחִיד", "בִּזְמַן", "שֶׁאֵין", "בְּרַגְלוֹ", "מַכָּה", "וְלֹא", "בַתְּפִלָּה", "וְלֹא", "בַקָּמִיעַ", "בִּזְמַן", "שֶׁאֵינוֹ", "מִן", "הַמּוּמְחֶה", "וְלֹא", "בַשִּׁרְיוֹן", "וְלֹא", "בַקַּסְדָּא", "וְלֹא", "בַמַּגָּפַיִים", "וְאִם", "יָצָא", "אֵינוֹ", "חַיָיב", "חַטָּאת:"]

abbrev barred1182 (single wound amulet expert : Bool) := (single && !wound) || (amulet && !expert)

theorem textualCase (w e : Bool) :
    ((words.drop 6).take 6 = ["וְלֹא", "בַיָחִיד", "בִּזְמַן", "שֶׁאֵין", "בְּרַגְלוֹ", "מַכָּה"] ∧
     (words.drop 14).take 6 = ["וְלֹא", "בַקָּמִיעַ", "בִּזְמַן", "שֶׁאֵינוֹ", "מִן", "הַמּוּמְחֶה"]) ∧
    (barred1182 true w true e = false ↔ w = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 6).take 6 = ["וְלֹא", "בַיָחִיד", "בִּזְמַן", "שֶׁאֵין", "בְּרַגְלוֹ", "מַכָּה"] ∧
     (words.drop 14).take 6 = ["וְלֹא", "בַקָּמִיעַ", "בִּזְמַן", "שֶׁאֵינוֹ", "מִן", "הַמּוּמְחֶה"]) ∧
    (barred1182 true false true e ≠ barred1182 true true true e ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.OneShoeAndAnUncertifiedAmulet
