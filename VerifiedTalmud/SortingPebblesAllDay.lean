import VerifiedTalmud.Catalog
/-! 7:2:33. The first flag records taking a dried fig’s bulk into the hand and sorting it. The second records working all day. Liability follows the quantity taken into the hand in both of Rabbi Yudan’s cases. -/
namespace Talmud.SortingPebblesAllDay
open Catalog

def words : List String := ["וְהַבּוֹרֵר.", "אָמַר", "רִבִּי", "יוּדָן.", "יֵשׁ", "שֶׁהוּא", "בוֹרֵר", "צְרוֹרוֹת", "כָּל", "הַיּוֹם", "וְאֵינוֹ", "מִתְחַיֵיב.", "יֵשׁ", "שֶׁהוּא", "נוֹטֵל", "כִּגְרוֹגֶרֶת", "וּמִיָּד", "מִתְחַיֵיב.", "הֵיךְ", "עֲבִידָה.", "הָיָה", "יוֹשֵׁב", "עַל", "גַּבֵּי", "כְרִי", "וּבָרַר", "צְרוֹרוֹת", "כָּל", "הַיּוֹם", "אֵינוֹ", "מִתְחַיֵיב.", "נָטַל", "לְתוֹךְ", "יָדוֹ", "כִּגְרוֹגֶרֶת", "וּבִירֵר", "חַיָיב."]

abbrev liable (inHand _allDay : Bool) := inHand

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yudan» then decide ((words.drop 3).take 1 = ["יוּדָן."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 20).take 11 = ["הָיָה", "יוֹשֵׁב", "עַל", "גַּבֵּי", "כְרִי", "וּבָרַר", "צְרוֹרוֹת", "כָּל", "הַיּוֹם", "אֵינוֹ", "מִתְחַיֵיב."]) ∧
    (liable false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (h d : Bool) :
    (inPassage «rabbi-yudan» = true ∧
     (words.drop 31).take 6 = ["נָטַל", "לְתוֹךְ", "יָדוֹ", "כִּגְרוֹגֶרֶת", "וּבִירֵר", "חַיָיב."]) ∧
    (liable h d = liable h (!d)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

end Talmud.SortingPebblesAllDay
