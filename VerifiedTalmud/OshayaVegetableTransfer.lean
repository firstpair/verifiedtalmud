import VerifiedTalmud.Catalog
/-! 7:1:4. For the two explicit cases, a stipulation covering both oneself and others removes the need to convey an interest in the vegetables. The question contrasts both with neither. The partial decision table makes no ruling for a stipulation covering only one side. -/
namespace Talmud.OshayaVegetableTransfer
open Catalog

def words : List String := ["רִבִּי", "הוֹשַׁעְיָא", "הָיָה", "לוֹ", "תְּנַאי", "וַדַּאי.", "חָדָא", "אִיתָא", "בִשְּׁלָה", "יֶרֶק", "אַנְשִׁיָית", "מְתַקְּנָתָהּ.", "אֲתַת", "לְגַבֵּי", "רִבִּי", "הוֹשַׁעְיָא", "וְשָלַח", "לְזַבְדִּי", "בֶּן", "לֵוִי", "דִּיתַקֵּן", "לֵילָא.", "רִבִּי", "בָּא", "בַּר", "מַמָּל", "בְּעֵי", "וְלָא", "הֲוָה", "זַבְדִּי", "בַּר", "לֵוִי", "צְרִיךְ", "מְזַכֵּיא", "לְרִבִּי", "הוֹשַׁעְיָא", "בְּיַרְקָא.", "רִבִּי", "זְעִירָא", "בְּעֵי", "מַה", "נָן", "קַיָימִין.", "אִי", "בְּשֶׁיֵּשׁ", "לוֹ", "תְּנַאי", "עָלָיו", "וְעַל", "אֲחֵרִים", "אֵינוֹ", "צָרִיךְ", "לְזַכּוֹתוֹ", "בְּיֶרֶק.", "וְאִם", "בְּשֶׁאֵין", "לוֹ", "תְּנַאי", "לֹא", "עָלָיו", "וְלֹא", "עַל", "אֲחֵרִים", "צָרִיךְ", "לְזַכּוֹתוֹ", "בְּיֶרֶק.", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "בְשֵׁם", "רִבִּי", "אַבָּהוּ", "אִיתְתָבַת", "וְלֹא", "זְכִי", "זַבְדִּי", "בֶּן", "לֵוִי", "לְרִבִּי", "הוֹשַׁעְיָא", "בְּיַרְקָא."]

def needsShare (self others : Bool) : Option Bool := if self = others then some (!self) else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 0).take 2 = ["רִבִּי", "הוֹשַׁעְיָא"]) else
  if p = «zavdi-b-levi» then decide ((words.drop 76).take 3 = ["זַבְדִּי", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 66).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 71).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem textualCase (s o : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «zavdi-b-levi» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 47).take 7 = ["עָלָיו", "וְעַל", "אֲחֵרִים", "אֵינוֹ", "צָרִיךְ", "לְזַכּוֹתוֹ", "בְּיֶרֶק."] ∧
     (words.drop 58).take 8 = ["לֹא", "עָלָיו", "וְלֹא", "עַל", "אֲחֵרִים", "צָרִיךְ", "לְזַכּוֹתוֹ", "בְּיֶרֶק."]) ∧
    (needsShare s o = some false ↔ s = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

theorem consequence (s o : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «zavdi-b-levi» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 37).take 3 = ["רִבִּי", "זְעִירָא", "בְּעֵי"] ∧
     (words.drop 54).take 4 = ["וְאִם", "בְּשֶׁאֵין", "לוֹ", "תְּנַאי"]) ∧
    (needsShare s o = none ↔ s ≠ o) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.OshayaVegetableTransfer
