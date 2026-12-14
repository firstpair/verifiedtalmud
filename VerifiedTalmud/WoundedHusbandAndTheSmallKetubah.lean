import VerifiedTalmud.Catalog
/-! 89b:5–7. Her ketubah is large and the damages small, so he would lose much for little. The flags mark each. Four zuz of damages against twenty-five (sela of the minimum ketubah); he will not lose the larger for the smaller. -/
namespace Talmud.WoundedHusbandAndTheSmallKetubah
open Catalog

def paragraph5 : List String := ["כגון", "דנפיש", "כתובתה", "דמשום", "ההוא", "פורתא", "לא", "מפסיד", "טובא"]
def paragraph6 : List String := ["ואי", "דנפישא", "כתובתה", "מכתובה", "דאורייתא", "נוקמא", "אכתובה", "דאורייתא", "ואידך", "תזבנה", "ניהליה", "בחבליה"]
def paragraph7 : List String := ["כגון", "דלא", "נפישא", "כתובתה", "מכתובה", "דאורייתא", "דהוי", "חבליה", "ארבעה", "זוזי", "דמשום", "ארבעה", "זוזי", "לא", "מפסיד", "עשרים", "וחמשה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev deterred (largeKetubah smallDamages : Bool) := largeKetubah && smallDamages
abbrev notWorthDivorce (damages ketubah : Nat) : Prop := damages < ketubah

theorem textualCase (s : Bool) :
    ((words.drop 0).take 9 = ["כגון", "דנפיש", "כתובתה", "דמשום", "ההוא", "פורתא", "לא", "מפסיד", "טובא"]) ∧
    (deterred true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d k : Nat) :
    ((words.drop 27).take 11 = ["דהוי", "חבליה", "ארבעה", "זוזי", "דמשום", "ארבעה", "זוזי", "לא", "מפסיד", "עשרים", "וחמשה"]) ∧
    (d = 4 → k = 25 → notWorthDivorce d k) := by
  refine ⟨by decide, ?_⟩
  unfold notWorthDivorce
  omega

end Talmud.WoundedHusbandAndTheSmallKetubah
