import VerifiedTalmud.Catalog
/-! 10b:15–16. The first flag marks that he picked up consecrated property, the second that he gave it to another. Like one who spends consecrated money, he is liable only when it leaves his hand. Giving the stone or beam to another, he is liable and the other is not, though both lifted it; this is the halakha “like mountains hanging by a hair”. -/
namespace Talmud.MountainsHangingByAHairInMeila
open Catalog

def paragraph15 : List String := ["אמר", "רב", "אשי", "מאי", "קושיא", "דלמא", "מידי", "דהוה", "אמוציא", "מעות", "הקדש", "לחולין"]
def paragraph16 : List String := ["אלא", "אמר", "רב", "אשי", "לא", "נצרכא", "אלא", "לכדתנן", "נטל", "אבן", "או", "קורה", "של", "הקדש", "הרי", "זה", "לא", "מעל", "נתנה", "לחבירו", "הוא", "מעל", "וחבירו", "לא", "מעל", "מכדי", "מישקל", "שקלה", "מה", "לי", "הוא", "ומה", "לי", "חבירו", "היינו", "כהררין", "התלויין", "בשערה"]

def words : List String := paragraph15 ++ paragraph16
abbrev misused (tookIt gaveFriend : Bool) : Bool := gaveFriend
abbrev friendMisused (receivedFromHim lifted : Bool) : Bool := lifted && !receivedFromHim

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 5).take 7 = ["דלמא", "מידי", "דהוה", "אמוציא", "מעות", "הקדש", "לחולין"]) ∧
    (misused t true = true ∧ misused t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 32).take 5 = ["הוא", "מעל", "וחבירו", "לא", "מעל"]) ∧
    (misused true true = true ∧ friendMisused true l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MountainsHangingByAHairInMeila
