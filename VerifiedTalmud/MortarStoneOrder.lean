import VerifiedTalmud.Catalog
/-! 12:1:3. For the person placing the stone, Rabbi Yose and the first view agree exactly when mortar was laid first in the two sequences compared. Recognizing the stone alone as building makes the stone ruling independent of whether mortar is already present. -/
namespace Talmud.MortarStoneOrder
open Catalog

def words : List String := ["תֵּנֵּי.", "אֶחָד", "מֵבִיא", "אֶת", "הָאֶבֶן", "וְאֶחָד", "מֵבִיא", "אֶת", "הַטִּיט.", "הַמֵּבִיא", "אֶת", "הַטִּיט", "חַיָיב.", "רִבִּי", "יוֹסֵה", "אוֹמֵר.", "שְׁנֵיהֶן", "חַיָיבִין.", "סָבַר", "רִבִּי", "יוֹסֵי.", "אֶבֶן", "בְּלֹא", "טִיט", "בִּנְיָין.", "הַכֹּל", "מוֹדִין", "שֶׁאִם", "נָתַן", "אֶת", "הַטִּיט", "תְּחִילָּה", "וְאַחַר", "כָּךְ", "נָתַן", "אֶת", "הָאֶבֶן", "שֶׁהוּא", "חַיָיב.", "הַבַּנַּאי", "שֵׁיִּישֵׁב", "אֶת", "הָאֶבֶן", "בְּרֹאשׁ", "הַדִּימוֹס", "חַיָיב.", "לְמִי", "נִצְרְכָה.", "לְרַבָּנִן.", "וְהָהֵן", "דַּעֲבַד", "דַּפִּין", "וְהָהֵן", "דַּעֲבַד", "סַפְיָין.", "חַיָיב", "מִשּׁוּם", "בּוֹנֶה."]

def stone (yose mortarFirst : Bool) := yose || mortarFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 13).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 9).take 9 = ["הַמֵּבִיא", "אֶת", "הַטִּיט", "חַיָיב.", "רִבִּי", "יוֹסֵה", "אוֹמֵר.", "שְׁנֵיהֶן", "חַיָיבִין."] ∧
     (words.drop 25).take 14 = ["הַכֹּל", "מוֹדִין", "שֶׁאִם", "נָתַן", "אֶת", "הַטִּיט", "תְּחִילָּה", "וְאַחַר", "כָּךְ", "נָתַן", "אֶת", "הָאֶבֶן", "שֶׁהוּא", "חַיָיב."]) ∧
    (stone true m = stone false m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 7 = ["סָבַר", "רִבִּי", "יוֹסֵי.", "אֶבֶן", "בְּלֹא", "טִיט", "בִּנְיָין."] ∧
     (words.drop 28).take 11 = ["נָתַן", "אֶת", "הַטִּיט", "תְּחִילָּה", "וְאַחַר", "כָּךְ", "נָתַן", "אֶת", "הָאֶבֶן", "שֶׁהוּא", "חַיָיב."]) ∧
    (stone v true ≠ stone v false ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.MortarStoneOrder
