import VerifiedTalmud.Catalog
/-! 1:1:12–13. The discussion infers exemption in Galilee and obligation in Judea from the Galilean saying. The southern saying supplies the converse allocation. In each region precisely one of these two herbs is obligated. -/
namespace Talmud.ReversingTheRegionalHerbRulings
open Catalog

def paragraph12 : List String := ["וְהַגּוּפְנָן", "שָׁמֵירָה.", "מַה", "בֵּין", "בִּיהוּדָה", "בֵּין", "בַּגָּלִיל.", "מִן", "מַה", "דְמַתְלִין", "לָהּ", "מְתַל", "בְּגָלִילָא.", "שׁוֹמֵרָה", "שְׁמַר", "מָרָהּ", "מִן", "מְתַל", "לָךְ", "עִם", "תַּבְלָיָיא.", "הָדָא", "אָמְרָה", "בְּגָלִיל", "פָּטוּר", "וּבִיהוּדָה", "חַיָיב."]
def paragraph13 : List String := ["כּוּסְבְּרָה", "כּוּסְבָּרָתָא.", "מַה", "בֵּין", "בִּיהוּדָה", "בֵּין", "בַּגָּלִיל.", "מִן", "מַה", "דְמַתְלִין", "לָהּ", "מְתַל", "בְּדְּרוֹמָה.", "כּוּסְבְּרָה", "כּוּסְבָּרָתָה", "מִן", "מְתַלִיךְ", "עִם", "תַּבְלָיָיא.", "הָדָא", "אָמְרָה", "בְּגָלִיל", "חַיֶיבֶת", "וּבִיהוּדָה", "פְטוּרָה."]

def words : List String := paragraph12 ++ paragraph13
abbrev liable503 (coriander galilee : Bool) := coriander == galilee

theorem textualCase (g : Bool) :
    ((words.drop 0).take 2 = ["וְהַגּוּפְנָן", "שָׁמֵירָה."] ∧
     (words.drop 21).take 6 = ["הָדָא", "אָמְרָה", "בְּגָלִיל", "פָּטוּר", "וּבִיהוּדָה", "חַיָיב."]) ∧
    (liable503 false g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 27).take 2 = ["כּוּסְבְּרָה", "כּוּסְבָּרָתָא."] ∧
     (words.drop 46).take 6 = ["הָדָא", "אָמְרָה", "בְּגָלִיל", "חַיֶיבֶת", "וּבִיהוּדָה", "פְטוּרָה."]) ∧
    (liable503 true g ≠ liable503 false g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.ReversingTheRegionalHerbRulings
