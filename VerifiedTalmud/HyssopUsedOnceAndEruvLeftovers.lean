import VerifiedTalmud.Catalog
/-! 7:8:3. Uses are counted. A hyssop used for sprinkling once is still a fit hyssop. Rabbi Yose here is the Amora; the project identifies him with Rabbi Yose bar Zevida, an assumption. Uses are counted. After the first use the rest counts as leftovers, and the same holds for the eruv. -/
namespace Talmud.HyssopUsedOnceAndEruvLeftovers
open Catalog

def words : List String := ["כַּמָּה", "הֵן", "שִׁיֵרֵי", "עֵירוּב.", "כַּיי", "דָמַר", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה.", "אֵזוֹב", "שֶׁהִזָּה", "בוֹ", "פַּעַם", "אֶחָד", "כָּשֵׁר.", "מִיכָּן", "וָאֵילַךְ", "שִׁיֵּרִיים.", "אוֹף", "הָכָא", "כֵן."]

abbrev fitHyssop (uses : Nat) : Bool := decide (uses ≤ 1)
abbrev leftovers (uses : Nat) : Bool := decide (1 < uses)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 5).take 3 = ["דָמַר", "רִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 8).take 3 = ["בְשֵׁם", "רִבִּי", "הוֹשַׁעְיָה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 11).take 5 = ["אֵזוֹב", "שֶׁהִזָּה", "בוֹ", "פַּעַם", "אֶחָד"]) ∧
    (fitHyssop 1 = true ∧ fitHyssop 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 17).take 3 = ["מִיכָּן", "וָאֵילַךְ", "שִׁיֵּרִיים."]) ∧
    (leftovers 2 = true ∧ leftovers 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HyssopUsedOnceAndEruvLeftovers
