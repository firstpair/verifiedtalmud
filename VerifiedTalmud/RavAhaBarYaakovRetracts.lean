import VerifiedTalmud.Catalog
/-! 29b:4. If Rabbi Yehuda learns eating from seeing (first flag) and that account stands (second flag false), consecrated leaven, like a gentile’s, would be permitted after Passover. With the retraction (second flag) the inference no longer permits consecrated leaven, whatever the first flag. -/
namespace Talmud.RavAhaBarYaakovRetracts
open Catalog

def words : List String := ["והא", "רב", "אחא", "בר", "יעקב", "הוא", "דאמר", "דר'", "יהודה", "יליף", "שאור", "דאכילה", "משאור", "דראייה", "אלא", "הדר", "ביה", "רב", "אחא", "בר", "יעקב", "מההיא"]

abbrev consecratedLeavenPermitted (eatingFromSeeing retracted : Bool) := eatingFromSeeing && !retracted

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 1).take 5 = ["רב", "אחא", "בר", "יעקב", "הוא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 3 = ["דר'", "יהודה", "יליף"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 7 = ["דר'", "יהודה", "יליף", "שאור", "דאכילה", "משאור", "דראייה"]) ∧
    (consecratedLeavenPermitted true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 7 = ["הדר", "ביה", "רב", "אחא", "בר", "יעקב", "מההיא"]) ∧
    (consecratedLeavenPermitted e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RavAhaBarYaakovRetracts
