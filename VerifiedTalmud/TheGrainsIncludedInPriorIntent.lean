import VerifiedTalmud.Catalog
/-! 5:3:3. The three constructors refer to broken grain, grain left at the sides, and grain within chaff. Test inclusion in the original designation. The first coordinate is tithes due. The second is a fresh heave separation, required in the model only if the original intent failed to include the grain. -/
namespace Talmud.TheGrainsIncludedInPriorIntent
open Catalog

def words : List String := ["מַהוּ", "מוֹצִיא", "מַעְשְׂרוֹת.", "הָא", "תְרוּמָה", "לֹא.", "שֶׁהַתּוֹרֵם", "בְּלִבּוֹ", "עַל", "הַקִּיטְעִין", "וְעַל", "הַצְּדָדִין", "וְעַל", "מַה", "שֶׁבְּתוֹךְ", "הַתֶּבֶן."]

inductive Grain1113 where
  | broken | sides | chaff
  deriving DecidableEq
open Grain1113
abbrev intended1113 := [broken,sides,chaff]
def dues1113 (g : Grain1113) := (true, decide (g ∉ intended1113))

theorem textualCase (g : Grain1113) :
    ((words.drop 6).take 10 = ["שֶׁהַתּוֹרֵם", "בְּלִבּוֹ", "עַל", "הַקִּיטְעִין", "וְעַל", "הַצְּדָדִין", "וְעַל", "מַה", "שֶׁבְּתוֹךְ", "הַתֶּבֶן."]) ∧
    (g ∈ intended1113) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Grain1113) :
    ((words.drop 0).take 6 = ["מַהוּ", "מוֹצִיא", "מַעְשְׂרוֹת.", "הָא", "תְרוּמָה", "לֹא."] ∧
     (words.drop 6).take 10 = ["שֶׁהַתּוֹרֵם", "בְּלִבּוֹ", "עַל", "הַקִּיטְעִין", "וְעַל", "הַצְּדָדִין", "וְעַל", "מַה", "שֶׁבְּתוֹךְ", "הַתֶּבֶן."]) ∧
    (dues1113 g = (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TheGrainsIncludedInPriorIntent
