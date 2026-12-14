import VerifiedTalmud.Catalog
/-! 1:2:9. Compare the bare mention of fibers with the more specific description transmitted by Zeira in Issi’s name. Holding the presence of fibers fixed, changing the color flag matters only if fibers have appeared. -/
namespace Talmud.ZeiraPeachFibers
open Catalog

def words : List String := ["הַפֶּרְסִיקִין", "מִשֶׁיַּטִּילוּ", "גִידִים.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "אִיסִּי", "מִשֶׁיַּטִּילוּ", "גִידִין", "אֲדוּמִין."]

abbrev specified (fibers red : Bool) := fibers && red

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 4).take 1 = ["זְעִירָא"]) else
  false

theorem textualCase (f r : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 0).take 3 = ["הַפֶּרְסִיקִין", "מִשֶׁיַּטִּילוּ", "גִידִים."] ∧
     (words.drop 3).take 7 = ["רִבִּי", "זְעִירָא", "בְשֵׁם", "אִיסִּי", "מִשֶׁיַּטִּילוּ", "גִידִין", "אֲדוּמִין."]) ∧
    (specified f r ≠ f ↔ f = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

theorem consequence (f a b : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 7).take 3 = ["מִשֶׁיַּטִּילוּ", "גִידִין", "אֲדוּמִין."]) ∧
    (specified f a ≠ specified f b ↔ f = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> cases b <;> decide

end Talmud.ZeiraPeachFibers
