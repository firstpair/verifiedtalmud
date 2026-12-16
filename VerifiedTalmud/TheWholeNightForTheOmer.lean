import VerifiedTalmud.Catalog
/-! 2:7:1. Represent the night by a positive number of equal slots numbered from zero. Apply the same rule to harvesting the omer and burning the specified portions. Given two offsets inside a single day or night, timing depends only on matching the assigned period. No clock boundaries are assumed. -/
namespace Talmud.TheWholeNightForTheOmer
open Catalog

def words : List String := ["משנה:", "כָּל", "הַלַּיְלָה", "כָּשֵׁר", "לִקְצִירַת", "הָעוֹמֶר", "לְהֶקְטֵר", "חֲלָבִים", "וְאֵיבָרִים.", "זֶה", "הַכְּלָל", "דָּבָר", "שֶׁמִּצְוָתוֹ", "בַּיּוֹם", "כָּשֵׁר", "כָּל", "הַיּוֹם.", "וּשֶׁמִּצְוָותוֹ", "בַּלַּיְלָה", "כָּשֵׁר", "כָּל", "הַלַּיְלָה:"]

abbrev eligible1120 (byNight night : Bool) (offset duration : Nat) := byNight = night ∧ offset < duration

theorem textualCase (n : Nat) :
    ((words.drop 1).take 8 = ["כָּל", "הַלַּיְלָה", "כָּשֵׁר", "לִקְצִירַת", "הָעוֹמֶר", "לְהֶקְטֵר", "חֲלָבִים", "וְאֵיבָרִים."]) ∧
    (0 < n → eligible1120 true true (n-1) n ∧ ¬ eligible1120 true true n n) := by
  refine ⟨by decide, ?_⟩
  simp [eligible1120] <;> omega

theorem consequence (a b : Bool) (x y n : Nat) :
    ((words.drop 9).take 13 = ["זֶה", "הַכְּלָל", "דָּבָר", "שֶׁמִּצְוָתוֹ", "בַּיּוֹם", "כָּשֵׁר", "כָּל", "הַיּוֹם.", "וּשֶׁמִּצְוָותוֹ", "בַּלַּיְלָה", "כָּשֵׁר", "כָּל", "הַלַּיְלָה:"]) ∧
    (x < n → y < n → (eligible1120 a b x n ↔ eligible1120 a b y n)) := by
  refine ⟨by decide, ?_⟩
  intro hx hy
  simp [eligible1120,hx,hy]

end Talmud.TheWholeNightForTheOmer
