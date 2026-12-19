import VerifiedTalmud.Catalog
/-! 1:3:5. The full area. Only their need. -/
namespace Talmud.PlowForTheTrees
open Catalog

def words : List String := ["וְחוֹרְשִׁין", "כָּל", "בֵּית", "סְאָה", "בִּשְׁבִילָן", "שֶׁנֶּאֱמַר", "בֶּחָרִיש", "וּבַקָּצִיר", "תִּשְׁבּוֹת.", "לָא", "אַתְיָא", "דְּלָא", "עַל", "רֵישָׁא", "אֵין", "חוֹרְשִׁין", "לָהֶן", "אֶלָּא", "צוֹרְכָן", "שֶׁנֶּאֱמַר", "בֶּחָרִיש", "וּבַקָּצִיר", "תִּשְׁבּוֹת."]

abbrev needOnly4565 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["וְחוֹרְשִׁין", "כָּל", "בֵּית", "סְאָה", "בִּשְׁבִילָן"]) ∧
    (needOnly4565 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 5 = ["אֵין", "חוֹרְשִׁין", "לָהֶן", "אֶלָּא", "צוֹרְכָן"]) ∧
    (needOnly4565 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlowForTheTrees
