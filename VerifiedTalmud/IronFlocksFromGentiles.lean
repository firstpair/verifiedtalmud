import VerifiedTalmud.Catalog
/-! 5:5:1. The flag says whether from a Jew. Allowed. -/
namespace Talmud.IronFlocksFromGentiles
open Catalog

def words : List String := ["משנה:", "אֵין", "מְקַבְּלִין", "צֹאן", "בַּרְזֶל", "מִיִּשְׂרָאֵל", "מִפְּנֵי", "שֶׁהוּא", "רִיבִּית.", "אֲבָל", "מְקַבְּלִין", "צֹאן", "בַּרְזֶל", "מִהַגּוֹיִם", "וְלֹוִין", "מֵהֶן", "וּמַלְוִין", "אוֹתָן", "בְּרִיבִּית", "וְכֵן", "בְּגֵר", "תּוֹשָׁב.", "מַלְוֶה", "הוּא", "יִשְׂרָאֵל", "מָעוֹתָיו", "שֶׁל", "נָכְרִי", "מִדַּעַת", "הַנָּכְרִי", "אֲבָל", "לֹא", "מִדַּעַת", "יִשְׂרָאֵל."]

abbrev allowed3133 (fromJew : Bool) : Bool := !fromJew

theorem textualCase  :
    ((words.drop 1).take 8 = ["אֵין", "מְקַבְּלִין", "צֹאן", "בַּרְזֶל", "מִיִּשְׂרָאֵל", "מִפְּנֵי", "שֶׁהוּא", "רִיבִּית."]) ∧
    (allowed3133 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["אֲבָל", "מְקַבְּלִין", "צֹאן", "בַּרְזֶל", "מִהַגּוֹיִם"]) ∧
    (allowed3133 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IronFlocksFromGentiles
