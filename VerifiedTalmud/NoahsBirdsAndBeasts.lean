import VerifiedTalmud.Catalog
/-! 115b:18. From Noah’s offering of every clean animal and bird. The first flag marks a domestic animal, the second a wild one. “Animal” is taken literally and includes wild animals, so a wild animal is fit too. -/
namespace Talmud.NoahsBirdsAndBeasts
open Catalog

def words : List String := ["אמר", "מר", "הכל", "כשירין", "להקריב", "מנא", "הני", "מילי", "אמר", "רב", "הונא", "דאמר", "קרא", "(בראשית", "ח,", "כ)", "ויבן", "נח", "מזבח", "לה'", "ויקח", "מכל", "הבהמה", "הטהורה", "ומכל", "עוף", "הטהור", "בהמה", "כמשמעו", "חיה", "בכלל", "בהמה"]

abbrev fitBeforeTabernacle (domestic wild : Bool) : Bool := domestic || wild

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 9).take 2 = ["רב", "הונא"]) else
  if p = «noah» then decide ((words.drop 17).take 1 = ["נח"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «noah» = true ∧
     (words.drop 16).take 3 = ["ויבן", "נח", "מזבח"]) ∧
    (fitBeforeTabernacle true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «noah» = true ∧
     (words.drop 27).take 5 = ["בהמה", "כמשמעו", "חיה", "בכלל", "בהמה"]) ∧
    (fitBeforeTabernacle false true = true ∧ fitBeforeTabernacle d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.NoahsBirdsAndBeasts
