import VerifiedTalmud.Catalog
/-! 1:10:3. A true flag marks a cooked dish and a false flag bread. The difference explains why the rules for the two foods differ. -/
namespace Talmud.BreadAndCookedDish
open Catalog

def words : List String := ["אֵין", "נוֹתְנִין", "אֶת", "הַפַּת", "לַתַּנּוּר", "כול׳.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "אַסִּי.", "זְרִיזוֹת", "הֵן", "הַנָּשִׁים", "בַּפַּת", "יוֹתֵר", "מִן", "הַתַּבְשִׁיל.", "מַה", "בֵין", "פַּת", "וּמַה", "בֵין", "תַּבְשִׁיל.", "תַּבְשִׁיל", "דַּרְכּוֹ", "לֶאֱכוֹל", "רוֹתֵחַ.", "פַּת", "אֵין", "דַּרְכּוֹ", "לוֹכַל", "רוֹתַחַת.", "תַּמָּן", "אָמְרִין.", "פַּת", "חַמָּה", "חַמָּתָהּ", "בְּצִידָּהּ.", "צִּירְעָה", "צוֹנִין.", "עַקְרָב", "חַמִּין.", "מָאן", "דְּמִיחְלַף", "סַכָּנָה."]

abbrev eatenHot (dish : Bool) := dish

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 7).take 3 = ["יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-assi» then decide ((words.drop 12).take 1 = ["אַסִּי."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 26).take 4 = ["תַּבְשִׁיל", "דַּרְכּוֹ", "לֶאֱכוֹל", "רוֹתֵחַ."] ∧
     (words.drop 30).take 5 = ["פַּת", "אֵין", "דַּרְכּוֹ", "לוֹכַל", "רוֹתַחַת."]) ∧
    (eatenHot d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 13).take 7 = ["זְרִיזוֹת", "הֵן", "הַנָּשִׁים", "בַּפַּת", "יוֹתֵר", "מִן", "הַתַּבְשִׁיל."]) ∧
    (eatenHot true ≠ eatenHot false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreadAndCookedDish
