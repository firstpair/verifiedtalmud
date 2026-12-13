import VerifiedTalmud.Catalog
/-! 3:5:8. Compare the order of the two groups in the cited speeches. The explanations of precedence are separate from the list order. -/
namespace Talmud.EldersAndHeads
open Catalog

def words : List String := ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "רֹאשׁ", "וְזָקֵן", "זָקֵן", "קוֹדֵם.", "שֶׁאֵינוֹ", "רֹאשׁ", "אִם", "אֵינוֹ", "זָקֵן.", "מַה", "טַעֲמֵהּ.", "אַתֶּם", "נִצָּבִים", "הַיּוֹם", "כּוּלְּכֶם", "וגו׳.", "וּכְתִיב.", "וַיֶּאֱסֹף", "יְהוֹשֻׁעַ", "אֶת", "כָּל", "זִקְנֵי", "יִשְׂרָאֵל", "שְׁכֶמָה.", "מֹשֶׁה", "הִקְדִּים", "רָאשִׁים", "לִזְקֵינִים.", "יְהוֹשֻׁעַ", "הִקְדִּים", "זְקֵינִים", "לָרָאשִׁים.", "מֹשֶׁה", "עַל", "יְדֵי", "שֶׁהָיוּ", "הַכֹּל", "תַּלְמִידָיו", "הִקְדִּים", "רָאשִׁים", "לִזְקֵנִים.", "יְהוֹשֻׁעַ", "עַל", "יְדֵי", "שֶׁלֹּא", "הָיוּ", "הַכֹּל", "תַּלְמִידָיו", "הִקְדִּים", "זְקֵינִים", "לָרָאשִׁים.", "מֹשֶׁה", "עַל", "שֶׁלֹּא", "צָרַךְ", "לָהֶם", "בְּכִיבּוּשׁ", "הָאָרֶץ", "הִקְדִּים", "רָאשִׁים", "לִזְקֵנִים.", "יְהוֹשֻׁעַ", "עַל", "יְדֵי", "שֶׁצָּרַךְ", "לָהֶם", "בְּכִיבּוּשׁ", "הָאָרֶץ", "הִקְדִּים", "זְקֵנִים", "לָרָאשִׁים.", "מֹשֶׁה", "עַל", "יְדֵי", "שֶׁלֹּא", "נִתְיַיגֵּעַ", "בְּתַלְמוּד", "תּוֹרָה", "הִקְדִּים", "רָאשִׁים", "לִזְקֵנִים.", "יְהוֹשֻׁעַ", "עַל", "יְדֵי", "שֶׁנִּתְיַיגֵּעַ", "בְּתַלְמוּד", "תּוֹרָה", "הִקְדִּים", "זְקֵנִים", "לָרָאשִׁים.", "רִבִּי", "יְהוֹשֻׁעַ", "דְּסִיכְנִין", "בְּשֵׁם", "רִבִּי", "לֵוִי.", "מֹשֶׁה", "עַל", "יְדֵי", "שֶׁצָּפָה", "בְרוּחַ", "הַקּוֹדֶשׁ", "שֶׁעֲתִידִין", "יִשְׂרָאֵל", "לְהִיסְתַּבֵּר", "בַּמַּלְכִיּוֹת", "וְרָאשֵׁיהֶן", "עוֹמְדִין", "עַל", "גַּבֵּיהֶן", "הִקְדִּים", "רָאשִׁים", "לִזְקֵנִים."]

inductive Group where | heads | elders deriving DecidableEq
def order (p : Person) := if p = «moses» then [Group.heads,.elders] else [.elders,.heads]

def inPassage (p : Person) : Bool :=
  if p = «rebbi-joshua-from-sikhnin» then decide ((words.drop 95).take 3 = ["רִבִּי", "יְהוֹשֻׁעַ", "דְּסִיכְנִין"]) else
  if p = «rabbi-levi» then decide ((words.drop 98).take 3 = ["בְּשֵׁם", "רִבִּי", "לֵוִי."]) else
  if p = «moses» then decide ((words.drop 29).take 2 = ["מֹשֶׁה", "הִקְדִּים"]) else
  if p = «joshua» then decide ((words.drop 33).take 2 = ["יְהוֹשֻׁעַ", "הִקְדִּים"]) else
  false

theorem reversal  :
    (inPassage «rebbi-joshua-from-sikhnin» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 29).take 4 = ["מֹשֶׁה", "הִקְדִּים", "רָאשִׁים", "לִזְקֵינִים."] ∧
     (words.drop 33).take 4 = ["יְהוֹשֻׁעַ", "הִקְדִּים", "זְקֵינִים", "לָרָאשִׁים."]) ∧
    (order «moses» = (order «joshua»).reverse ∧ (order «moses»).head? ≠ (order «joshua»).head?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem membership (g : Group) :
    (inPassage «rebbi-joshua-from-sikhnin» = true ∧
     inPassage «rabbi-levi» = true ∧
     inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 43).take 3 = ["הִקְדִּים", "רָאשִׁים", "לִזְקֵנִים."] ∧
     (words.drop 73).take 3 = ["הִקְדִּים", "זְקֵנִים", "לָרָאשִׁים."]) ∧
    (g ∈ order «moses» ∧ g ∈ order «joshua») := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.EldersAndHeads
