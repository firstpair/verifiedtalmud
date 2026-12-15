import VerifiedTalmud.Catalog
/-! 8:3:6–7. Classify the cited uses by material. Rebbi Yose bar Hanina specifies a gusher for the first pair. Distinguish the small crevice from the small hole without inferring a numerical difference in their sizes. -/
namespace Talmud.TheSmallOpeningAndTheCrevice
open Catalog

def paragraph6 : List String := ["זֶפֶת", "וְגָפְרִית", "כְּדֵי", "לַעֲשׂוֹת", "נֶקֶב.", "רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָא", "אָמַר.", "בִּמְזַנֵּיק", "שָׁנוּ."]
def paragraph7 : List String := ["שַׁעֲוָה", "כְּדֵי", "לִיתֵּן", "עַל", "פִּי", "נֶקֶב", "קָטָן.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "כְּדֵי", "לִיתֵּן", "עַל", "פִּי", "סֶדֶק", "קָטָן."]

def words : List String := paragraph6 ++ paragraph7
inductive Repair where | gusher | smallHole | smallCrevice deriving DecidableEq
abbrev wax (r : Repair) := r != .gusher
abbrev statedByHiyya (r : Repair) := r == .smallCrevice

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 5).take 4 = ["רִבִּי", "יוֹסֵי", "בַּר", "חֲנִינָא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 20).take 2 = ["רִבִּי", "חִיָיה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 5 = ["זֶפֶת", "וְגָפְרִית", "כְּדֵי", "לַעֲשׂוֹת", "נֶקֶב."] ∧
     (words.drop 10).take 2 = ["בִּמְזַנֵּיק", "שָׁנוּ."] ∧
     (words.drop 12).take 7 = ["שַׁעֲוָה", "כְּדֵי", "לִיתֵּן", "עַל", "פִּי", "נֶקֶב", "קָטָן."]) ∧
    (wax .gusher = false ∧ wax .smallHole = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Repair) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 19).take 9 = ["תַּנֵּי", "רִבִּי", "חִיָיה.", "כְּדֵי", "לִיתֵּן", "עַל", "פִּי", "סֶדֶק", "קָטָן."]) ∧
    (wax r = true ∧ statedByHiyya r = true ↔ r = .smallCrevice) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheSmallOpeningAndTheCrevice
