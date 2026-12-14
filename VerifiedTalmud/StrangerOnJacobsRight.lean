import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 91a:15–17. Rabbi Shmuel bar Naḥmani says he appeared as a gentile, whom one keeps on the right. Rav Shmuel bar Aḥa reports before Rav Pappa, in the name of Rava bar Ulla, that he appeared as a scholar, on whose right one does not walk. The Rabbis say he came from behind and struck both; on the other readings one side was struck. -/
namespace Talmud.StrangerOnJacobsRight
open Catalog

def paragraph15 : List String := ["רבי", "שמואל", "בר", "נחמני", "אמר", "כעובד", "כוכבים", "נדמה", "לו", "דאמר", "מר", "ישראל", "שנטפל", "לו", "עובד", "כוכבים", "בדרך", "טופלו", "לימינו"]
def paragraph16 : List String := ["רב", "שמואל", "בר", "אחא", "קמיה", "דרב", "פפא", "משמיה", "דרבא", "בר", "עולא", "אמר", "כת\"ח", "נדמה", "לו", "דאמר", "מר", "המהלך", "לימין", "רבו", "הרי", "זה", "בור"]
def paragraph17 : List String := ["ורבנן", "מאחוריה", "אתא", "ונשייה", "בתרוייהו"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev companionOnRight (gentile scholar : Bool) := gentile || scholar
abbrev thighsStruck (cameFromBehind : Bool) : Nat := if cameFromBehind then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 0).take 4 = ["רבי", "שמואל", "בר", "נחמני"]) else
  if p = «rav-shmuel-b-aha» then decide ((words.drop 19).take 4 = ["רב", "שמואל", "בר", "אחא"]) else
  if p = «rav-pappa» then decide ((words.drop 24).take 2 = ["דרב", "פפא"]) else
  if p = «rava-bar-ulla» then decide ((words.drop 27).take 3 = ["דרבא", "בר", "עולא"]) else
  false

theorem textualCase (g s : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rav-shmuel-b-aha» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava-bar-ulla» = true ∧
     (words.drop 11).take 8 = ["ישראל", "שנטפל", "לו", "עובד", "כוכבים", "בדרך", "טופלו", "לימינו"] ∧
     (words.drop 36).take 6 = ["המהלך", "לימין", "רבו", "הרי", "זה", "בור"]) ∧
    (companionOnRight g s = false ↔ g = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rav-shmuel-b-aha» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rava-bar-ulla» = true ∧
     (words.drop 43).take 4 = ["מאחוריה", "אתא", "ונשייה", "בתרוייהו"]) ∧
    (thighsStruck true = 2 ∧ thighsStruck false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StrangerOnJacobsRight
