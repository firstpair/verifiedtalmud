import VerifiedTalmud.Catalog
/-! 3:1:5–8. Like a tree. Two. -/
namespace Talmud.FenceLikeTree
open Catalog

def paragraph5 : List String := ["הָיָה", "שָׁם", "גֶּדֶר", "כְּמָן", "דְּהוּא", "אִילָן.", "הָיוּ", "שְׁנַיִם."]
def paragraph6 : List String := ["עַד", "כְּדוֹן", "בִּמְעוּרָבִין", "מִיכָּן", "וּמִיכָּן.", "הֲרֵי", "מֲעוּרָבִין", "מִצַּד", "אֶחָד", "אוֹ", "בִשְׁלֹשָׁה", "תְלָמִים", "שֶׁל", "פַּתִּיחַ", "אוֹ", "אֲפִילוּ", "כָּל", "שֶׁהוּא."]
def paragraph7 : List String := ["הַמְנַמֵּר", "שָׂדֵהוּ", "כו׳.", "כְּהַדֵּין", "נִימְרָה.", "מָקוֹם", "הַזְּבָלִין", "עוֹלִין", "תְּחִילָּה", "נִמְרָה", "קְרִיי", "לָהּ."]
def paragraph8 : List String := ["עַד", "כְּדוֹן", "כְּשֶׁהָיָה", "יָבֵשׁ", "מִיכָּן", "וּמִיכָּן", "וְלַח", "בְּאֶמְצַע.", "הָיָה", "לַח", "מִיכָּן", "וּמִיכָּן", "יָבֵשׁ", "בְּאֶמְצַע."]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev fields5063 : Nat := 2

theorem textualCase  :
    ((words.drop 0).take 6 = ["הָיָה", "שָׁם", "גֶּדֶר", "כְּמָן", "דְּהוּא", "אִילָן."]) ∧
    (fields5063 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 2 = ["הָיוּ", "שְׁנַיִם."]) ∧
    (fields5063 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FenceLikeTree
