import VerifiedTalmud.Catalog
/-! 4:5:2–3. Scripture. Even. -/
namespace Talmud.EvenPartOfWife
open Catalog

def paragraph2 : List String := ["הלכה:", "אֵילּוּ", "שֶׁבֵּית", "דִּין", "מְקַנִּין", "לָהֶן", "כול׳.", "בְּנֵי", "יִשְׂרָאֵל."]
def paragraph3 : List String := ["וִיקַנֵּא", "וְיַשְׁקֶינָּה.", "גְּזֵירַת", "הַכָּתוּב", "הִיא", "וְהֵבִיא", "הָאִישׁ", "אֶת", "אִשְׁתּוֹ", "אֶל", "הַכֹּהֵן.", "וְלֹא", "יְקַנֶּא", "לָהּ.", "הַתּוֹרָה", "אָמְרָה.", "וְקִינֵּא", "אֶת", "אִשְׁתּוֹ.", "וְקִינֵּא", "אֶת", "אִשְׁתּוֹ.", "אֲפִילוּ", "מִקְצַת", "אִשְׁתּוֹ."]

def words : List String := paragraph2 ++ paragraph3
abbrev partial5645 : Bool := true

theorem textualCase  :
    ((words.drop 11).take 3 = ["גְּזֵירַת", "הַכָּתוּב", "הִיא"]) ∧
    (partial5645 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 3 = ["אֲפִילוּ", "מִקְצַת", "אִשְׁתּוֹ."]) ∧
    (partial5645 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EvenPartOfWife
