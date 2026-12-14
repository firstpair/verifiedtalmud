import VerifiedTalmud.Catalog
/-! 15b:17–18. Rav answers Shmuel that the robber sold every right that would come to him. Mar Zutra and Rav Ashi give one each. Mar Zutra is not linked, since the name has several bearers. -/
namespace Talmud.RobberBuysFromTheOwner
open Catalog

def paragraph17 : List String := ["בעא", "מיניה", "שמואל", "מרב", "חזר", "ולקחה", "מבעלים", "הראשונים", "מהו", "אמר", "ליה", "מה", "מכר", "לו", "ראשון", "לשני", "כל", "זכות", "שתבא", "לידו"]
def paragraph18 : List String := ["מאי", "טעמא", "מר", "זוטרא", "אמר", "ניחא", "ליה", "דלא", "נקרייה", "גזלנא", "רב", "אשי", "אמר", "ניחא", "ליה", "דליקו", "בהמנותיה"]

def words : List String := paragraph17 ++ paragraph18
abbrev buyerKeeps (soldByRobber laterBought : Bool) := !soldByRobber || laterBought

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 2).take 1 = ["שמואל"]) else
  if p = «rav» then decide ((words.drop 3).take 1 = ["מרב"]) else
  if p = «rav-ashi» then decide ((words.drop 30).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 9 = ["מה", "מכר", "לו", "ראשון", "לשני", "כל", "זכות", "שתבא", "לידו"]) ∧
    (buyerKeeps true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 22).take 15 = ["מר", "זוטרא", "אמר", "ניחא", "ליה", "דלא", "נקרייה", "גזלנא", "רב", "אשי", "אמר", "ניחא", "ליה", "דליקו", "בהמנותיה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RobberBuysFromTheOwner
