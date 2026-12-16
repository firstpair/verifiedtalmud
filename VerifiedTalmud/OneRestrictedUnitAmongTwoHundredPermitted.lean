import VerifiedTalmud.Catalog
/-! 3:6:1. Each constructor stands for the item after the specified change. Interpret the Hebrew one and two hundred as one restricted unit plus two hundred permitted units. Count the original restricted unit in the final total. The same arithmetic applies in each of the five cases. -/
namespace Talmud.OneRestrictedUnitAmongTwoHundredPermitted
open Catalog

def words : List String := ["משנה:", "נִתְפַּצְּעוּ", "הָאֱגוֹזִים", "נִתְפָּרְדוּ", "הָרִימּוֹנִים", "נִתְפַּתְּחוּ", "הֶחָבִיּוֹת", "נֶחְתְּכוּ", "הַדִּלּוּעִים", "נִתְפָּרְשׂוּ", "הַכִּכָּרוֹת", "יַעֲלוּ", "בְּאֶחָד", "וּמָאתַיִם."]

inductive Changed1142 where
  | nuts | pomegranates | jars | gourds | loaves
  deriving DecidableEq
open Changed1142
abbrev enough1142 (_kind : Changed1142) (allowed : Nat) := 200 ≤ allowed

theorem textualCase (a b : Changed1142) (n : Nat) :
    ((words.drop 1).take 13 = ["נִתְפַּצְּעוּ", "הָאֱגוֹזִים", "נִתְפָּרְדוּ", "הָרִימּוֹנִים", "נִתְפַּתְּחוּ", "הֶחָבִיּוֹת", "נֶחְתְּכוּ", "הַדִּלּוּעִים", "נִתְפָּרְשׂוּ", "הַכִּכָּרוֹת", "יַעֲלוּ", "בְּאֶחָד", "וּמָאתַיִם."]) ∧
    (enough1142 a n ↔ enough1142 b n) := by
  refine ⟨by decide, ?_⟩
  exact Iff.rfl

theorem consequence (n : Nat) :
    ((words.drop 11).take 3 = ["יַעֲלוּ", "בְּאֶחָד", "וּמָאתַיִם."]) ∧
    (¬ enough1142 nuts n ∧ enough1142 nuts (n+1) ↔ n+2 = 201) := by
  refine ⟨by decide, ?_⟩
  unfold enough1142
  omega

end Talmud.OneRestrictedUnitAmongTwoHundredPermitted
