import VerifiedTalmud.Catalog
/-! 1:1:5. A bed is a furrow at the roots of the tree. Only a furrow at the roots is a bed. -/
namespace Talmud.BedsAroundTheRoots
open Catalog

def words : List String := ["וְאֵין", "עוֹשִׂין", "עוּגִיּוֹת", "לַגְּפָנִים.", "אֵילּוּ", "הֵן", "עוּגִיּוֹת", "אֵילּוּ", "הֵן", "הַבָּדִידִין", "שֶׁבָעִיקָּרֵי", "אֵילָּנוֹת.", "כַּיי", "דְתַנִּינָן", "תַּמָּן.", "יַד", "הַבָּדִיד", "אַרְבָּעָה."]

abbrev bed2191 (furrow atRoot : Bool) := furrow && atRoot

theorem textualCase (f r : Bool) :
    ((words.drop 4).take 8 = ["אֵילּוּ", "הֵן", "עוּגִיּוֹת", "אֵילּוּ", "הֵן", "הַבָּדִידִין", "שֶׁבָעִיקָּרֵי", "אֵילָּנוֹת."]) ∧
    (bed2191 f r = true ↔ f = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

theorem consequence  :
    ((words.drop 0).take 4 = ["וְאֵין", "עוֹשִׂין", "עוּגִיּוֹת", "לַגְּפָנִים."]) ∧
    (bed2191 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BedsAroundTheRoots
