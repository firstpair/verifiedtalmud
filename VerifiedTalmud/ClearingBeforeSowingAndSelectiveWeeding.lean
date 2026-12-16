import VerifiedTalmud.Catalog
/-! 2:3:1. Use distinct operation times and measure the stump and a single handbreadth in the same small units. The alternative requires prior cutting and a strict height bound. Restrict to the listed spontaneous growths. Either selective intervention activates the instruction to leave only one kind. -/
namespace Talmud.ClearingBeforeSowingAndSelectiveWeeding
open Catalog

def words : List String := ["משנה:", "זְרוּעָה", "וְנִמְלַךְ", "לִיטְעָהּ", "לֹא", "יֹאמַר", "אֶטַּע", "וְאַחַר", "כָּךְ", "אוֹפֵךְ.", "אֶלָּא", "הוֹפֵךְ", "וְאַחַר", "כָּךְ", "נוֹטֵעַ.", "נְטוּעָה", "וְנִמְלַךְ", "לְזוֹרְעָהּ", "לֹא", "יֹאמַר", "אֶזְרַע", "וְאַחַר", "כָּךְ", "אַשָּׁרֵשׁ.", "אֶלָּא", "מְשָׁרֵשׁ", "וְאַחַר", "כָּךְ", "זוֹרֵעַ.", "אִם", "רָצָה", "גּוֹמֵם", "עַד", "פָּחוֹת", "מִטֶּפַח", "וְזוֹרֵעַ", "וְאַחַר", "כָּךְ", "מְשָׁרֵשׁ.", "הָיתָה", "שָׂדֵהוּ", "זְרוּעָה", "קַנֵּבִּס", "אוֹ", "לוּף", "לֹא", "יְהֵא", "זוֹרֵעַ", "וּבָא", "עַל", "גַּבֵּיהֶן", "שֶׁאֵינָן", "עוֹשִׂין", "אֶלָּא", "לִשְלֹשׁ", "שָׁנִים.", "תְּבוּאָה", "שֶׁעָלוּ", "בָהּ", "סְפִיחֵי", "אִסָּטִיס", "וְכֵן", "מָקוֹם", "הַגְּרָנוֹת", "שֶׁעָלוּ", "בָהֶן", "מִינִין", "הַרְבֶּה", "וְכֵן", "תִּלְתָּן", "שֶׁהֶעֱלָת", "מִינֵי", "עֲשָׂבִים", "אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לְנַכֵּשׁ.", "וְאִם", "נִיכֵּשׁ", "אוֹ", "כִיסַּח", "אוֹמֵר", "לוֹ", "עֲקוֹר", "אֶת", "הַכֹּל", "חוּץ", "מִמִּין", "אֶחָד."]

abbrev permitted1091 (cut root sow height limit : Nat) := root < sow ∨ (cut < sow ∧ sow < root ∧ height < limit)
abbrev reduce1091 (weeded cut : Bool) := weeded || cut

theorem textualCase (c r s h u : Nat) :
    ((words.drop 24).take 15 = ["אֶלָּא", "מְשָׁרֵשׁ", "וְאַחַר", "כָּךְ", "זוֹרֵעַ.", "אִם", "רָצָה", "גּוֹמֵם", "עַד", "פָּחוֹת", "מִטֶּפַח", "וְזוֹרֵעַ", "וְאַחַר", "כָּךְ", "מְשָׁרֵשׁ."]) ∧
    (s < r → (permitted1091 c r s h u ↔ c < s ∧ h < u)) := by
  refine ⟨by decide, ?_⟩
  unfold permitted1091
  omega

theorem consequence (w c : Bool) :
    ((words.drop 73).take 16 = ["אֵין", "מְחַיְיבִין", "אוֹתוֹ", "לְנַכֵּשׁ.", "וְאִם", "נִיכֵּשׁ", "אוֹ", "כִיסַּח", "אוֹמֵר", "לוֹ", "עֲקוֹר", "אֶת", "הַכֹּל", "חוּץ", "מִמִּין", "אֶחָד."]) ∧
    (reduce1091 w c = false ↔ w = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases c <;> decide

end Talmud.ClearingBeforeSowingAndSelectiveWeeding
