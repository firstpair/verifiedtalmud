import VerifiedTalmud.Catalog
/-! 4:1:1. Compare the holders of the listed payments before and after death, given a court appearance in the lifetime of the father. Evaluate only after death. The timing of appearance determines whether the payments ever entered the paternal estate. -/
namespace Talmud.CourtAppearanceAndTheBrothersClaim
open Catalog

def words : List String := ["משנה:", "נַעֲרָה", "שֶׁנִּתְפַּתְּתָה", "בָּשְׁתָּהּ", "וּפְגָמָהּ", "וּקְנָסָהּ", "לְאָבִיהָ", "וְהַצַּעַר", "בִּתְפוּסָה.", "עָמְדָה", "בְבֵית", "דִּין", "עַד", "שֶׁלֹּא", "מֵת", "הָאָב", "הֲרֵי", "הֵן", "שֶׁלָּאָב.", "מֵת", "הָאָב", "הֲרֵי", "הֵן", "שֶׁלָּאַחִין.", "לֹא", "הִסְפִּיקָה", "לַעֲמוֹד", "בְּבֵית", "דִּין", "עַד", "שֶׁמֵּת", "הָאָב", "הֲרֵי", "הֵן", "שֶׁלְּעַצמָהּ."]

inductive Owner1068 where
  | father | brothers | daughter
  deriving DecidableEq
open Owner1068
def owner1068 (appearedDuringLife fatherDied : Bool) : Owner1068 := if appearedDuringLife then (if fatherDied then brothers else father) else daughter

theorem textualCase (dead : Bool) :
    ((words.drop 9).take 15 = ["עָמְדָה", "בְבֵית", "דִּין", "עַד", "שֶׁלֹּא", "מֵת", "הָאָב", "הֲרֵי", "הֵן", "שֶׁלָּאָב.", "מֵת", "הָאָב", "הֲרֵי", "הֵן", "שֶׁלָּאַחִין."]) ∧
    (owner1068 true dead = brothers ↔ owner1068 true dead ≠ father) := by
  refine ⟨by decide, ?_⟩
  cases dead <;> decide

theorem consequence (early : Bool) :
    ((words.drop 19).take 16 = ["מֵת", "הָאָב", "הֲרֵי", "הֵן", "שֶׁלָּאַחִין.", "לֹא", "הִסְפִּיקָה", "לַעֲמוֹד", "בְּבֵית", "דִּין", "עַד", "שֶׁמֵּת", "הָאָב", "הֲרֵי", "הֵן", "שֶׁלְּעַצמָהּ."]) ∧
    ((owner1068 early true = daughter ↔ early = false) ∧ (owner1068 early true = brothers ↔ early = true)) := by
  refine ⟨by decide, ?_⟩
  cases early <;> decide

end Talmud.CourtAppearanceAndTheBrothersClaim
