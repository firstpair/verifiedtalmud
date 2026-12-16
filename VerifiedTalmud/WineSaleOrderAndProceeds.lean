import VerifiedTalmud.Catalog
/-! 5:10:1. Use event times for fixing the price and measuring. A common delay preserves the required order. For distinct event times forbidden proceeds correspond to measuring first. Simultaneity is outside the comparison. -/
namespace Talmud.WineSaleOrderAndProceeds
open Catalog

def words : List String := ["משנה:", "הַמּוֹכֵר", "יֵינוֹ", "לַנָּכְרִי", "פָּסַק", "עַד", "שֶׁלֹּא", "מָדַד", "דָּמָיו", "מוּתָּרִין.", "מָדַד", "עַד", "שֶׁלֹּא", "פָסַק", "דָּמָיו", "אֲסוּרִין.", "נָטַל", "אֶת", "הַמַּשְׁפֵּךְ", "וּמָדַד", "לְתוֹךְ", "צְלוֹחִיתוֹ", "שֶׁל", "נָכְרִי", "וּנְטָלוֹ", "וּמָדַד", "לְתוֹךְ", "צְלוֹחִיתוֹ", "שֶׁל", "יִשְׂרָאֵל", "אִם", "יֶשׁ", "בּוֹ", "עַקֶּבֶת", "יַיִן", "אָסוּר.", "הַמְעָרֶה", "מִכֶּלִי", "אֶל", "כֶּלִי", "אֶת", "שֶׁעֵרָה", "מִמֶּנּוּ", "מוּתָּר", "אֶת", "שֶׁעֵרָה", "לְתוֹכוֹ", "אָסוּר:"]

abbrev proceeds357 (price measure : Nat) := price < measure

theorem textualCase (p m d : Nat) :
    ((words.drop 4).take 6 = ["פָּסַק", "עַד", "שֶׁלֹּא", "מָדַד", "דָּמָיו", "מוּתָּרִין."]) ∧
    (proceeds357 (p+d) (m+d) ↔ proceeds357 p m) := by
  refine ⟨by decide, ?_⟩
  unfold proceeds357
  omega

theorem consequence (p m : Nat) :
    ((words.drop 10).take 6 = ["מָדַד", "עַד", "שֶׁלֹּא", "פָסַק", "דָּמָיו", "אֲסוּרִין."]) ∧
    (p ≠ m → (¬ proceeds357 p m ↔ m < p)) := by
  refine ⟨by decide, ?_⟩
  unfold proceeds357
  omega

end Talmud.WineSaleOrderAndProceeds
