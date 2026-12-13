import VerifiedTalmud.Catalog
/-! 122a:9. Model twelve equal tribal shares and a separate portion for the prince. The combined amount equals thirteen ordinary shares precisely when the prince receives one full ordinary share. Equality is an explicit extra assumption. Given twelve fixed positive allotments, a thirteenth positive allotment is possible exactly if the total exceeds the first twelve. The amount of that excess uniquely fixes the size of the additional portion. -/
namespace Talmud.HisdaAndTheThirteenthShare
open Catalog

def words : List String := ["אמר", "מר", "עתידה", "ארץ", "ישראל", "שתתחלק", "לשלשה", "עשר", "שבטים", "אידך", "למאן", "אמר", "רב", "חסדא", "לנשיא", "דכתיב", "(יחזקאל", "מח,", "יט)", "והעובד", "העיר", "יעבדוהו", "מכל", "שבטי", "ישראל", "אמר", "ליה", "רב", "פפא", "לאביי", "אימא", "רונגר", "בעלמא", "לא", "סלקא", "דעתך", "דכתיב", "(יחזקאל", "מח,", "כא)", "והנותר", "לנשיא", "מזה", "ומזה", "לתרומת", "הקדש", "ולאחוזת", "העיר"]

def total (ordinary extra : Nat) := 12*ordinary+extra

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 12).take 2 = ["רב", "חסדא"]) else
  if p = «rav-pappa» then decide ((words.drop 27).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 29).take 1 = ["לאביי"]) else
  false

theorem textualCase (u p : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 7 = ["עתידה", "ארץ", "ישראל", "שתתחלק", "לשלשה", "עשר", "שבטים"] ∧
     (words.drop 9).take 6 = ["אידך", "למאן", "אמר", "רב", "חסדא", "לנשיא"]) ∧
    (total u p = 13*u ↔ p = u) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem consequence (u p t : Nat) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 30).take 3 = ["אימא", "רונגר", "בעלמא"] ∧
     (words.drop 40).take 4 = ["והנותר", "לנשיא", "מזה", "ומזה"]) ∧
    (0 < u → total u p = t → (0 < p ↔ 12*u < t) ∧ p = t-12*u) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

end Talmud.HisdaAndTheThirteenthShare
