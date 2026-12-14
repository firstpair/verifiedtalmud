import VerifiedTalmud.Catalog
/-! 18a:7–8. The number is the oaths sworn; he is liable for only one. The first flag says he asked a sage to annul the first, the second that both oaths have the same content. The second then takes effect in its place. -/
namespace Talmud.TwoOathsNotToEat
open Catalog

def paragraph7 : List String := ["שבועה", "שלא", "אוכל", "שבועה", "שלא", "אוכל", "ואכל", "אינו", "חייב", "אלא", "אחת", "אמר", "רבא", "אם", "נשאל", "על", "הראשונה", "שניה", "חלה", "עליו", "ממאי", "מדלא", "קתני", "אינו", "אלא", "אחת", "וקתני", "אינו", "חייב", "אלא", "אחת", "רווחא", "הוא", "דלית", "לה", "כי", "מיתשיל", "על", "חבירתה", "חיילא"]
def paragraph8 : List String := ["לישנא", "אחרינא", "חיובא", "הוא", "דליכא", "הא", "שבועה", "איכא", "למאי", "הלכתא", "לכדרבא", "דאמר", "רבא", "נשאל", "על", "הראשונה", "עלתה", "לו", "שניה", "תחתיה"]

def words : List String := paragraph7 ++ paragraph8
abbrev secondTakesEffect (askedOnFirst sameOath : Bool) := askedOnFirst && sameOath
abbrev offerings (oaths : Nat) : Nat := min oaths 1

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 3 = ["אמר", "רבא", "אם"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["ואכל", "אינו", "חייב", "אלא", "אחת"]) ∧
    (n = 2 → offerings n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold offerings
  omega

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 7 = ["אם", "נשאל", "על", "הראשונה", "שניה", "חלה", "עליו"]) ∧
    (secondTakesEffect a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoOathsNotToEat
