import VerifiedTalmud.Catalog
/-! 5:6:1, 5:6:3. Encode each permitted region as a predicate on places. Private ownership and town ownership leave the applicable region unchanged when a different person draws. Water from the pilgrims’ cistern follows the drawer. Use the same permitted region for the finder of a vessel and the drawer at a pilgrims’ cistern. The comparison concerns the travel limit alone. -/
namespace Talmud.CisternsAndFoundObjects
open Catalog

def paragraph1 : List String := ["משנה:", "בּוֹר", "שֶׁל", "יָחִיד", "כְּרַגְלֵי", "יָחִיד.", "וְשֶׁל", "אַנְשֵׁי", "הָעִיר", "כְּרַגְלֵי", "אַנְשֵׁי", "אוֹתָהּ", "הָעִיר", "וְשֶׁל", "עוֹלֵי", "בָבֶל", "כְּרַגְלֵי", "הַמְמַלֵּא:"]
def paragraph3 : List String := ["הָדָא", "אָמְרָה.", "הַמּוֹצֵא", "כְּלִי", "בַדֶּרֶךְ", "הֲרֵי", "זוֹ", "כְרַגְלֵי", "הַמּוֹצֵא."]

def words : List String := paragraph1 ++ paragraph3
inductive Source where
  | privateWell | town | pilgrims | road
  deriving DecidableEq
def limits (source : Source) (owner citizens taker : Nat → Prop) :=
  match source with
  | .privateWell => owner
  | .town => citizens
  | .pilgrims | .road => taker

theorem whoseFeet (a c t u : Nat → Prop) :
    ((words.drop 1).take 5 = ["בּוֹר", "שֶׁל", "יָחִיד", "כְּרַגְלֵי", "יָחִיד."] ∧
     (words.drop 13).take 5 = ["וְשֶׁל", "עוֹלֵי", "בָבֶל", "כְּרַגְלֵי", "הַמְמַלֵּא:"]) ∧
    (limits .privateWell a c t = limits .privateWell a c u ∧ limits .town a c t = limits .town a c u ∧ limits .pilgrims a c t = t) := by
  refine ⟨by decide, ?_⟩
  exact ⟨rfl,rfl,rfl⟩

theorem foundVessel (a c t : Nat → Prop) (p : Nat) :
    ((words.drop 20).take 7 = ["הַמּוֹצֵא", "כְּלִי", "בַדֶּרֶךְ", "הֲרֵי", "זוֹ", "כְרַגְלֵי", "הַמּוֹצֵא."]) ∧
    ((limits .road a c t p ↔ limits .pilgrims a c t p) ∧ (limits .road a c t p ↔ t p)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨Iff.rfl,Iff.rfl⟩

end Talmud.CisternsAndFoundObjects
