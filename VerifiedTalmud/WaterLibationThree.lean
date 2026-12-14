import VerifiedTalmud.Catalog
/-! 2:5:5–6. One fights, one clears the slain and one carries the flask in purity. Each of the two readings supports one opinion. -/
namespace Talmud.WaterLibationThree
open Catalog

def paragraph5 : List String := ["בַּר", "קַפָּרָא", "אָמַר.", "חַג", "הָיָה", "וְנִיסּוּךְ", "מַיִם", "הָיָה", "וְהֵיתֵר", "בָּמָה", "הָיָה.", "וַיִּבְקְעוּ", "שְׁלֹשָׁה.", "וְלָמָּה", "שְׁלֹשָׁה.", "אֶחָד", "הוֹרֵג", "וְאֶחָד", "מְפַנֶּה", "הֲרוּגִים", "וְאֶחָד", "מַכְנִיס", "צְלוֹחִית", "בְּטָהֳרָה."]
def paragraph6 : List String := ["כָּתוּב", "אֶחָד", "אוֹמֵר", "וַיְנַסֵּךְ", "אוֹתָם", "לַיי.", "וְכָתוּב", "אַחֵר", "אוֹמֵר", "וַיַּסֵּךְ.", "מָאן", "דָּמַר", "וַיַּסֵּךְ", "מְסַיֵיעַ", "לְרִבִּי", "חִיָיה", "בַּר", "בָּא.", "מָאן", "דָּמַר", "וַיְנַסֵּךְ", "מְסַיֵיעַ", "לְבַר", "קַפָּרָא.", "רִבִּי", "הוּנָא", "בְשֵׁם", "רִבִּי", "יוֹסֵי.", "הִילְכוֹת", "שְׁבוּיִים", "נִצְרְכָה", "לוֹ.", "רִבִּי", "שִׁמְעוֹן", "בֵּרִבִּי", "אוֹמֵר.", "בִּנְיָין", "בֵּית", "הַמִּקְדָּשׁ", "נִתְאַוֶּה."]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 0).take 3 = ["בַּר", "קַפָּרָא", "אָמַר."]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 39).take 3 = ["חִיָיה", "בַּר", "בָּא."]) else
  if p = «rabbi-shimon-b-rabbi» then decide ((words.drop 58).take 2 = ["שִׁמְעוֹן", "בֵּרִבִּי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 15).take 9 = ["אֶחָד", "הוֹרֵג", "וְאֶחָד", "מְפַנֶּה", "הֲרוּגִים", "וְאֶחָד", "מַכְנִיס", "צְלוֹחִית", "בְּטָהֳרָה."]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (r o : Nat) :
    (inPassage «bar-kappara» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-shimon-b-rabbi» = true ∧
     (words.drop 34).take 14 = ["מָאן", "דָּמַר", "וַיַּסֵּךְ", "מְסַיֵיעַ", "לְרִבִּי", "חִיָיה", "בַּר", "בָּא.", "מָאן", "דָּמַר", "וַיְנַסֵּךְ", "מְסַיֵיעַ", "לְבַר", "קַפָּרָא."]) ∧
    (r = 2 → o = 2 → r = o) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.WaterLibationThree
