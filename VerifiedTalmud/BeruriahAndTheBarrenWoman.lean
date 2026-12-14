import VerifiedTalmud.Catalog
/-! 10a:5–7. A barren woman, he says, is told to sing because she has not given birth. The first flag says the barren one is the congregation of Israel, the second that she bore children for Gehenna. Israel is like a barren woman who bore no children destined for Gehenna like the heretic and his kind; the end of the verse promises her many children. -/
namespace Talmud.BeruriahAndTheBarrenWoman
open Catalog

def paragraph5 : List String := ["אמר", "לה", "ההוא", "צדוקי", "לברוריא", "כתיב", "(ישעיהו", "נד,", "א)", "רני", "עקרה", "לא", "ילדה", "משום", "דלא", "ילדה", "רני"]
def paragraph6 : List String := ["אמרה", "ליה", "שטיא", "שפיל", "לסיפיה", "דקרא", "דכתיב", "כי", "רבים", "בני", "שוממה", "מבני", "בעולה", "אמר", "ה'"]
def paragraph7 : List String := ["אלא", "מאי", "עקרה", "לא", "ילדה", "רני", "כנסת", "ישראל", "שדומה", "לאשה", "עקרה", "שלא", "ילדה", "בנים", "לגיהנם", "כותייכו:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev shouldSing (barrenOfIsrael childrenForGehenna : Bool) : Bool := barrenOfIsrael && !childrenForGehenna

def inPassage (p : Person) : Bool :=
  if p = «beruriah» then decide ((words.drop 2).take 3 = ["ההוא", "צדוקי", "לברוריא"]) else
  false

theorem textualCase  :
    (inPassage «beruriah» = true ∧
     (words.drop 13).take 4 = ["משום", "דלא", "ילדה", "רני"]) ∧
    (shouldSing false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «beruriah» = true ∧
     (words.drop 40).take 7 = ["שדומה", "לאשה", "עקרה", "שלא", "ילדה", "בנים", "לגיהנם"]) ∧
    (shouldSing true false = true ∧ shouldSing b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BeruriahAndTheBarrenWoman
