import VerifiedTalmud.Catalog
/-! 1:1:1. Use the Hebrew terms to avoid settling botanical identifications. Read adjacent entries in pairs following the opening wheat example. Allow either ordering of a named pair. Absence from the list alone does not establish a prohibition. -/
namespace Talmud.SixPairsOfSeeds
open Catalog

def words : List String := ["משנה:", "הַחִטִּים", "וְהַזְּוָנִין", "אֵינָן", "כִּלְאַיִם", "זֶה", "בְזֶה.", "הַשְּׂעוֹרִים", "וְשִׁבּוֹלֶת", "שׁוּעַל", "הַכּוּסְמִין", "וְהַשִּׁיפוֹן", "הַפּוּל", "וְהַסְּפִיר", "וְהַפּוּרְקְדָן", "וְהַטּוֹפֵחַ", "וּפוּל", "הַלָּבָן", "וְהַשְּׁעוּעִית", "אֵינָן", "כִּלְאַיִם", "זֶה", "בְזֶה."]

inductive Seed1791 where | wheat | zunin | barley | shibolet | kusmin | shifon | pol | sapir | porkedan | tofah | whiteBean | sheuit deriving DecidableEq
open Seed1791
abbrev pairs1791 := [(wheat,zunin),(barley,shibolet),(kusmin,shifon),(pol,sapir),(porkedan,tofah),(whiteBean,sheuit)]
abbrev listed1791 := pairs1791.flatMap (fun p => [p.1,p.2])

theorem textualCase  :
    ((words.drop 1).take 6 = ["הַחִטִּים", "וְהַזְּוָנִין", "אֵינָן", "כִּלְאַיִם", "זֶה", "בְזֶה."] ∧
     (words.drop 7).take 16 = ["הַשְּׂעוֹרִים", "וְשִׁבּוֹלֶת", "שׁוּעַל", "הַכּוּסְמִין", "וְהַשִּׁיפוֹן", "הַפּוּל", "וְהַסְּפִיר", "וְהַפּוּרְקְדָן", "וְהַטּוֹפֵחַ", "וּפוּל", "הַלָּבָן", "וְהַשְּׁעוּעִית", "אֵינָן", "כִּלְאַיִם", "זֶה", "בְזֶה."]) ∧
    (pairs1791.length = 6 ∧ listed1791.length = 12 ∧ listed1791.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Seed1791) :
    ((words.drop 1).take 6 = ["הַחִטִּים", "וְהַזְּוָנִין", "אֵינָן", "כִּלְאַיִם", "זֶה", "בְזֶה."]) ∧
    (((wheat,s) ∈ pairs1791 ∨ (s,wheat) ∈ pairs1791) ↔ s = zunin) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SixPairsOfSeeds
