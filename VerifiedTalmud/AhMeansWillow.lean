import VerifiedTalmud.Catalog
/-! 20a:8. The first flag selects Rav’s view (false: Shmuel, who says wood lit with willow), the second that the thing meant is the willow itself. The flags are as before. The man calling “who wants aḥvana” turned out to sell willow, which fits Rav’s view and not Shmuel’s. -/
namespace Talmud.AhMeansWillow
open Catalog

def words : List String := ["(ירמיהו", "לו,", "כב)", "והאח", "לפניו", "מבערת", "מאי", "אח", "אמר", "רב", "אחוונא", "ושמואל", "אמר", "עצים", "שנדלקו", "באחוונא", "ההוא", "דאמר", "להו", "מאן", "בעי", "אחוונא", "אשתכח", "ערבתא"]

abbrev matchesView (ravView itemIsWillow : Bool) := ravView == itemIsWillow

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 8).take 3 = ["אמר", "רב", "אחוונא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 11).take 3 = ["ושמואל", "אמר", "עצים"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 3 = ["אמר", "רב", "אחוונא"]) ∧
    (matchesView true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 16).take 8 = ["ההוא", "דאמר", "להו", "מאן", "בעי", "אחוונא", "אשתכח", "ערבתא"]) ∧
    (matchesView v true = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.AhMeansWillow
