import VerifiedTalmud.Catalog
/-! 9:1:14. For the case subject to the three restrictions, model protection by released liquid, dryness and the absence of cut status. Timing alone then matters only for a dry intact item. Treat removing the tip and the specified grouped case as separate grounds for counting the item as cut. With the first two conditions met, either one blocks the exception. -/
namespace Talmud.AbbaBarMamalAndTheLentils
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "בָּא", "בַּר", "מָמָל", "מַתְנִיתָא", "בְּשֶׁנְּתָנוֹ", "מִשֶּׁהוֹצִיאוּ", "עֲדָשִׁים", "מֵימֵיהֶן.", "עֲדָשִׁין", "צוֹפְרוֹת", "אוֹתוֹ", "שֶׁלֹּא", "יִתֵּן.", "אֲבָל", "אִם", "נְתָנוֹ", "עַד", "שֶׁלֹּא", "הוֹצִיאוּ", "עֲדָשִׁין", "לֹא", "בְדָא.", "וּכְמָה", "דְאַתְּ", "אָמַר", "עֲדָשִׁים", "צוֹפְרוֹת", "אוֹתוֹ", "שֶׁלֹּא", "יִתֵּן.", "וְדִכְוָותָהּ", "עֲדָשִׁים", "צוֹפְרוֹת", "אוֹתוֹ", "שֶׁלֹּא", "יִבְלַע.", "הֵיךְ", "עֲבִידָה", "בָּצָל", "שֶׁל", "חוּלִין", "שֶׁנְּתָנוֹ", "לְתוֹךְ", "עֲדָשִׁים", "שֶׁל", "תְּרוּמָה", "אֲפִילוּ", "כֵן", "עֲדָשִׁים", "צוֹפְרוֹת", "אוֹתוֹ", "שֶׁלֹּא", "יִבְלַע.", "הָדָא", "דְְתֵימַר", "בְּיָבֵשׁ", "אֲבָל", "בְּלַח", "אָסוּר.", "בְּבָצָל", "וּבְקֵפַלּוֹט", "בֵּין", "לַח", "בֵּין", "יָבֵשׁ", "בֵּין", "שָׁלֵם", "בֵּין", "מְחוּתָּךְ", "אָסוּר.", "הֵעֱבִיר", "פִּטּוּמָתוֹ", "כִּמְחוּתָּךְ", "הוּא.", "הָיוּ", "שְׁנַיִם", "שְׁלֹשָׁה", "כִּמְחוּתָּכִין", "הֵן."]

def sheltered (released dry cut : Bool) := released && dry && !cut

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 1).take 4 = ["רִבִּי", "בָּא", "בַּר", "מָמָל"]) else
  false

theorem textualCase (d c : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 7).take 3 = ["מִשֶּׁהוֹצִיאוּ", "עֲדָשִׁים", "מֵימֵיהֶן."] ∧
     (words.drop 55).take 6 = ["הָדָא", "דְְתֵימַר", "בְּיָבֵשׁ", "אֲבָל", "בְּלַח", "אָסוּר."]) ∧
    (sheltered true d c ≠ sheltered false d c ↔ d = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

theorem consequence (tip group : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 72).take 4 = ["הֵעֱבִיר", "פִּטּוּמָתוֹ", "כִּמְחוּתָּךְ", "הוּא."] ∧
     (words.drop 76).take 5 = ["הָיוּ", "שְׁנַיִם", "שְׁלֹשָׁה", "כִּמְחוּתָּכִין", "הֵן."]) ∧
    (sheltered true true (tip || group) = false ↔ tip = true ∨ group = true) := by
  refine ⟨by decide, ?_⟩
  cases tip <;> cases group <;> decide

end Talmud.AbbaBarMamalAndTheLentils
