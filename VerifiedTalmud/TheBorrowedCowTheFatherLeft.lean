import VerifiedTalmud.Catalog
/-! 34b:6–7. The heirs are not liable for an accident. Payments: 0 nothing, 1 cheap meat price, 2 full value. If the father left a guarantee, the heirs pay in full; one version places this on the first clause and so disagrees with Rav Pappa, the other only on the last clause, which is Rav Pappa’s view. -/
namespace Talmud.TheBorrowedCowTheFatherLeft
open Catalog

def paragraph6 : List String := ["אמר", "רבא", "הניח", "להן", "אביהן", "פרה", "שאולה", "משתמשין", "בה", "כל", "ימי", "שאלתה", "מתה", "אין", "חייבין", "באונסה", "כסבורין", "של", "אביהם", "היא", "וטבחוה", "ואכלוה", "משלמין", "דמי", "בשר", "בזול", "הניח", "להן", "אביהן", "אחריות", "נכסים", "חייבין", "לשלם"]
def paragraph7 : List String := ["איכא", "דמתני", "לה", "ארישא", "ואיכא", "דמתני", "לה", "אסיפא", "מאן", "דמתני", "לה", "ארישא", "כל", "שכן", "אסיפא", "ופליגא", "דרב", "פפא", "ומאן", "דמתני", "לה", "אסיפא", "אבל", "ארישא", "לא", "והיינו", "דרב", "פפא"]

def words : List String := paragraph6 ++ paragraph7
abbrev heirsPay (died slaughteredUnaware guarantee : Bool) : Nat := if guarantee then 2 else if slaughteredUnaware then 1 else 0

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 49).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 12).take 4 = ["מתה", "אין", "חייבין", "באונסה"]) ∧
    (heirsPay true false false = 0 ∧ heirsPay false true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 33).take 8 = ["איכא", "דמתני", "לה", "ארישא", "ואיכא", "דמתני", "לה", "אסיפא"]) ∧
    (heirsPay false true true = 2 ∧ heirsPay true false true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheBorrowedCowTheFatherLeft
