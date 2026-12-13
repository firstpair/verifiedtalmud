import VerifiedTalmud.Catalog
/-! 1:1:32. Rabbi Abbahu asks about panels of three and twenty-three. In a staffing model with a specified number of shared members, twenty-three available judges suffice exactly when all three members of the smaller panel also sit on the larger one. The passage does not prescribe overlap. Under the two-panel hypothesis a pool of at least twenty-three permits an assignment, and the least possible overlap is twenty-six minus its size, truncated at zero. -/
namespace Talmud.AbbahuAndTheTwoCourtSizes
open Catalog

def words : List String := ["רִבִּי", "אַבָּהוּ", "שָׁאַל.", "שׁוֹר", "הַנִּסְקַל", "כְּרִבִּי", "מֵאִיר", "מָהוּ", "שֶׂיִּתֵּן", "הַכֶּסֶף", "בִּשְׁלֹשָׁה", "וְיִסָּקֵל", "בְּעֶשְׂרִים", "וּשְׁלֹשָׁה.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "שׁוֹר", "הַנִּסְקַל", "כּוּלּוֹ", "מָמוֹן", "הוּא", "וּגְזֵירַת", "הַכָּתוּב", "הוּא", "שֶׁיִּיסָּקֵל."]

def canSeat (available shared : Nat) := shared ≤ 3 ∧ 26-shared ≤ available

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 0).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-meir» then decide ((words.drop 5).take 2 = ["כְּרִבִּי", "מֵאִיר"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 16).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 7).take 7 = ["מָהוּ", "שֶׂיִּתֵּן", "הַכֶּסֶף", "בִּשְׁלֹשָׁה", "וְיִסָּקֵל", "בְּעֶשְׂרִים", "וּשְׁלֹשָׁה."] ∧
     (words.drop 22).take 3 = ["כּוּלּוֹ", "מָמוֹן", "הוּא"]) ∧
    (canSeat 23 s ↔ s = 3) := by
  refine ⟨by decide, ?_⟩
  unfold canSeat
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 8).take 3 = ["שֶׂיִּתֵּן", "הַכֶּסֶף", "בִּשְׁלֹשָׁה"] ∧
     (words.drop 11).take 3 = ["וְיִסָּקֵל", "בְּעֶשְׂרִים", "וּשְׁלֹשָׁה."]) ∧
    (23 ≤ n → canSeat n (26-n) ∧ ∀ s, canSeat n s → 26-n ≤ s) := by
  refine ⟨by decide, ?_⟩
  unfold canSeat; intro h; constructor; omega; intro s hs; omega

end Talmud.AbbahuAndTheTwoCourtSizes
