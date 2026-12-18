import VerifiedTalmud.Catalog
/-! 5:2:4. The flag says whether he is an Israel. He separates for what is not his. -/
namespace Talmud.NotHisToSeparate
open Catalog

def words : List String := ["עַד", "כְּדוֹן", "כֹּהֵן", "לֵוִי", "וְיִשְׂרָאֵל", "אִין", "יֹאמַר", "תְּרוּמַת", "מַעֲשֵׂר", "נִמְצָא", "מַפְרִישׁ", "עַל", "דָּבָר", "שֶׁאֵינוֹ", "שֵׁלּוֹ."]

abbrev ownsIt3050 (israel : Bool) : Bool := !israel

theorem textualCase  :
    ((words.drop 0).take 5 = ["עַד", "כְּדוֹן", "כֹּהֵן", "לֵוִי", "וְיִשְׂרָאֵל"]) ∧
    (ownsIt3050 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 6 = ["נִמְצָא", "מַפְרִישׁ", "עַל", "דָּבָר", "שֶׁאֵינוֹ", "שֵׁלּוֹ."]) ∧
    (ownsIt3050 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotHisToSeparate
