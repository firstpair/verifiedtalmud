import VerifiedTalmud.Catalog
/-! 6a:1. Rabbi Yohanan’s first-person recollection begins on 5b. The explanations refer to hot springs and an elevated riverbank respectively. The final explanation compares sweet fruit to the sound of a lyre. These are the identifications in this report before objections. -/
namespace Talmud.ThreeNamesInTheChildhoodReport
open Catalog

def words : List String := ["ואישתכח", "כוותי", "חמת", "זו", "טבריא", "ולמה", "נקרא", "שמה", "חמת", "על", "שום", "חמי", "טבריא", "רקת", "זו", "ציפורי", "ולמה", "נקרא", "שמה", "רקת", "משום", "דמידלייא", "כרקתא", "דנהרא", "כינרת", "זו", "גינוסר", "ולמה", "נקרא", "שמה", "כינרת", "דמתיקי", "פירא", "כקלא", "דכינרי"]

abbrev places691 := [("חמת","טבריא"),("רקת","ציפורי"),("כינרת","גינוסר")]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["ואישתכח", "כוותי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 3 = ["חמת", "זו", "טבריא"] ∧
     (words.drop 13).take 3 = ["רקת", "זו", "ציפורי"]) ∧
    (places691.take 2 = [("חמת","טבריא"),("רקת","ציפורי")]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 3 = ["כינרת", "זו", "גינוסר"]) ∧
    (places691.length = 3 ∧ places691.getLast? = some ("כינרת","גינוסר")) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeNamesInTheChildhoodReport
