import VerifiedTalmud.Catalog
/-! 1:1:6. For integral handbreadths impose the stated minimum depth and width and a gap strictly below three. Enlarging just the allowed gap from below three to below four would add exactly one gap size when both other tests pass. With the gap already small enough, a proposed increase to both dimensions gives a qualifying trench exactly when it covers both shortfalls. -/
namespace Talmud.YohananAndTheTrenchAtTheEntrance
open Catalog

def words : List String := ["לֹא", "הָיָה", "גָבוֹהַּ", "עֲשָׂרָה", "טְפָחִים", "צָרִיךְ", "לָחוֹק.", "כַּמָּה", "יְחוֹק.", "רִבִּי", "אָחָא", "אָמַר.", "אַרְבַּע", "אַמּוֹת", "כְּדֵי", "מָבוֹי.", "רִבִּי", "יוֹסֵה", "אָמַר.", "אַרְבָּעָה", "טְפָחִים", "כְּדֵי", "מָקוֹם.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "יוֹסֵה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "עוֹשֶׂה", "חָרִיץ", "עַל", "פֶּתַח", "הַמָּבוֹי", "עָמוֹק", "עֲשָׂרָה", "וְרָחָב", "אַרְבָּעָה", "וּמַתִּיר", "הַמָּבוֹי", "בֵּין", "מִבִּפְנִים", "בֵּין", "מִבַּחוּץ.", "וְהוּא", "שֶׁיְּהֵא", "בְּתוֹךְ", "שְׁלֹשָׁה", "לְכוֹתְלֵי", "הַמָּבוֹי.", "וַאֲפִילוּ", "כְּמָאן", "דָּמַר", "תַּמָּן", "אַרְבָּעָה.", "מוֹדֵי", "הָכָא", "בִשְׁלֹשָׁה.", "תַּמָּן", "חוּץ", "לַמָּבוֹי.", "בְּרַם", "הָכָא", "בְתוֹךְ", "הַמָּבוֹי."]

def trench (depth width gap : Nat) := 10 ≤ depth ∧ 4 ≤ width ∧ gap < 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 23).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 30).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 16).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  false

theorem textualCase (d w g : Nat) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 37).take 4 = ["עָמוֹק", "עֲשָׂרָה", "וְרָחָב", "אַרְבָּעָה"] ∧
     (words.drop 49).take 4 = ["בְּתוֹךְ", "שְׁלֹשָׁה", "לְכוֹתְלֵי", "הַמָּבוֹי."] ∧
     (words.drop 58).take 3 = ["מוֹדֵי", "הָכָא", "בִשְׁלֹשָׁה."]) ∧
    (((10 ≤ d ∧ 4 ≤ w ∧ g < 4) ∧ ¬ trench d w g) ↔ 10 ≤ d ∧ 4 ≤ w ∧ g = 3) := by
  refine ⟨by decide, ?_⟩
  unfold trench
  omega

theorem consequence (g d w a b : Nat) :
    (inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 32).take 5 = ["עוֹשֶׂה", "חָרִיץ", "עַל", "פֶּתַח", "הַמָּבוֹי"] ∧
     (words.drop 37).take 4 = ["עָמוֹק", "עֲשָׂרָה", "וְרָחָב", "אַרְבָּעָה"]) ∧
    (g < 3 → (trench (d+a) (w+b) g ↔ 10-d ≤ a ∧ 4-w ≤ b)) := by
  refine ⟨by decide, ?_⟩
  unfold trench
  omega

end Talmud.YohananAndTheTrenchAtTheEntrance
