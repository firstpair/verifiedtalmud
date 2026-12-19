import VerifiedTalmud.Catalog
/-! 17:3:1. The flag says whether knotted. Either way. -/
namespace Talmud.OliveReedWithKnot
open Catalog

def words : List String := ["משנה:", "קָנֶה", "שֶׁל", "זֵיתִים", "אִם", "יֶשׁ", "קֶשֶׁר", "בְּרֹאשׁוֹ", "מְקַבֵּל", "טוּמְאָה.", "וְאִם", "לָאו", "אֵין", "מְקַבֵּל", "טוּמְאָה.", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "נִיטָּל", "בַּשַּׁבָּת:"]

abbrev susceptible4258 (knot : Bool) : Bool := knot

theorem textualCase  :
    ((words.drop 1).take 9 = ["קָנֶה", "שֶׁל", "זֵיתִים", "אִם", "יֶשׁ", "קֶשֶׁר", "בְּרֹאשׁוֹ", "מְקַבֵּל", "טוּמְאָה."]) ∧
    (susceptible4258 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 6 = ["בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "נִיטָּל", "בַּשַּׁבָּת:"]) ∧
    (susceptible4258 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OliveReedWithKnot
