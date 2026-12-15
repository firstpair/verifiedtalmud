import VerifiedTalmud.Catalog
/-! 2:5:7. Take the negation to govern attribution to Rebbi Meïr of testing outside the proper time. Distinguish the truth of the embedded claim from whether it was taught by Rebbi Meïr. -/
namespace Talmud.DenialOfAnAttributionToMeir
open Catalog

def words : List String := ["לא", "שֶׁהָיָה", "רִבִּי", "מֵאִיר", "אוֹמֵר.", "הַמַּיִם", "בּוֹדְקִין", "אוֹתָהּ", "לְמַפְרֵעַ."]

abbrev compatible (attributesTest _testOccurs : Bool) := !attributesTest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 2 = ["רִבִּי", "מֵאִיר"]) else
  false

theorem textualCase (a t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 5 = ["לא", "שֶׁהָיָה", "רִבִּי", "מֵאִיר", "אוֹמֵר."] ∧
     (words.drop 5).take 4 = ["הַמַּיִם", "בּוֹדְקִין", "אוֹתָהּ", "לְמַפְרֵעַ."]) ∧
    (compatible a t = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 5).take 4 = ["הַמַּיִם", "בּוֹדְקִין", "אוֹתָהּ", "לְמַפְרֵעַ."]) ∧
    (compatible false true = true ∧ compatible false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DenialOfAnAttributionToMeir
