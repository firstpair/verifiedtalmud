import VerifiedTalmud.Catalog
/-! 68b:9–10. The value 2 stands for the World-to-Come and 1 for this world; 0 means no reward was earned through the act. Ashmedai himself is not named in these two paragraphs. The drunkard is wholly wicked, and the kindness lets him consume his reward in this world. -/
namespace Talmud.BlindManAndDrunkardOnTheRoad
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "בניהו", "מאי", "טעמא", "כי", "חזיתיה", "לההוא", "סמיא", "דהוה", "קא", "טעי", "באורחא", "אסיקתיה", "לאורחיה", "אמר", "ליה", "מכרזי", "עליה", "ברקיעא", "דצדיק", "גמור", "הוא", "ומאן", "דעבד", "ליה", "ניחא", "נפשיה", "זכי", "לעלמא", "דאתי"]
def paragraph10 : List String := ["ומאי", "טעמא", "כי", "חזיתיה", "לההוא", "רויא", "דקטעי", "באורחא", "אסיקתיה", "לאורחיה", "א\"ל", "מכרזי", "עליה", "ברקיעא", "דרשע", "גמור", "הוא", "ועבדי", "ליה", "ניחא", "נפשיה", "כי", "היכי", "דליכליה", "לעלמא"]

def words : List String := paragraph9 ++ paragraph10
abbrev rewardedIn (righteous helped : Bool) : Nat := if helped then (if righteous then 2 else 1) else 0

def inPassage (p : Person) : Bool :=
  if p = «beniyahu» then decide ((words.drop 2).take 1 = ["בניהו"]) else
  false

theorem textualCase  :
    (inPassage «beniyahu» = true ∧
     (words.drop 20).take 11 = ["דצדיק", "גמור", "הוא", "ומאן", "דעבד", "ליה", "ניחא", "נפשיה", "זכי", "לעלמא", "דאתי"]) ∧
    (rewardedIn true true = 2 ∧ rewardedIn true false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «beniyahu» = true ∧
     (words.drop 45).take 11 = ["דרשע", "גמור", "הוא", "ועבדי", "ליה", "ניחא", "נפשיה", "כי", "היכי", "דליכליה", "לעלמא"]) ∧
    (rewardedIn false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlindManAndDrunkardOnTheRoad
