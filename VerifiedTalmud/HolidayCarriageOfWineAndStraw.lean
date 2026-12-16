import VerifiedTalmud.Catalog
/-! 4:1:1. Keep the cargo attached to each method. The forward shoulder position occurs with wine, while taking the box in hand occurs with straw. The pile of straw is available unlike the stored wood. Even for that same available straw the choice of carrying method changes the outcome. -/
namespace Talmud.HolidayCarriageOfWineAndStraw
open Catalog

def words : List String := ["משנה:", "הַמֵּבִיא", "כַדֵּי", "יַיִן", "מִמָּקוֹם", "לְמָקוֹם", "לֹא", "יְבִיאֵם", "בַּסַּל", "וּבַקּוּפָּה", "אֲבָל", "מֵבִיא", "הוּא", "עַל", "כְּתֵפוֹ", "לְפָנָיו.", "הַמּוֹלִיךְ", "אֶת", "הַתֶּבֶן", "לֹא", "יַפְשִׁיל", "אֶת", "הַקּוּפָּה", "לַאֲחוֹרָיו", "אֲבָל", "נוֹטְלָהּ", "בְיָדוֹ.", "מַתְחִילִין", "בַּעֲרֵימַת", "הַתֶּבֶן", "אֲבָל", "לֹא", "בְעֵצִים", "שֶׁבַּמּוּקְצֶה:"]

inductive Load1011 where
  | wineBasket | wineBox | wineFront | strawBack | strawHand
  deriving DecidableEq
open Load1011
def allowed1011 : Load1011 → Bool
  | wineFront | strawHand => true
  | _ => false

theorem textualCase (l : Load1011) :
    ((words.drop 6).take 10 = ["לֹא", "יְבִיאֵם", "בַּסַּל", "וּבַקּוּפָּה", "אֲבָל", "מֵבִיא", "הוּא", "עַל", "כְּתֵפוֹ", "לְפָנָיו."] ∧
     (words.drop 19).take 8 = ["לֹא", "יַפְשִׁיל", "אֶת", "הַקּוּפָּה", "לַאֲחוֹרָיו", "אֲבָל", "נוֹטְלָהּ", "בְיָדוֹ."]) ∧
    (allowed1011 l = true ↔ l = wineFront ∨ l = strawHand) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    ((words.drop 16).take 3 = ["הַמּוֹלִיךְ", "אֶת", "הַתֶּבֶן"] ∧
     (words.drop 24).take 3 = ["אֲבָל", "נוֹטְלָהּ", "בְיָדוֹ."] ∧
     (words.drop 27).take 7 = ["מַתְחִילִין", "בַּעֲרֵימַת", "הַתֶּבֶן", "אֲבָל", "לֹא", "בְעֵצִים", "שֶׁבַּמּוּקְצֶה:"]) ∧
    (allowed1011 strawHand = true ∧ allowed1011 strawBack = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HolidayCarriageOfWineAndStraw
