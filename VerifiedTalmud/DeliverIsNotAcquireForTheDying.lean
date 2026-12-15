import VerifiedTalmud.Catalog
/-! 14b:8–10. The flags mark a dying giver and the view that “deliver” is like “acquire”. All agree it is not, so the money reaches the recipient’s heirs only when a dying man sent it. Rabbi Abba bar Memel is linked to the catalog’s Rebbi Abba b. Rebbi Mamal (רבי אבא בר ממל), an assumed identification. The flags mark a dying giver and the recipient’s presence when the money was given to the agent. Both baraitot concern a dying man; the money goes to the recipient’s heirs only if he was alive then. Rav Pappa then sets both in a healthy giver. -/
namespace Talmud.DeliverIsNotAcquireForTheDying
open Catalog

def paragraph8 : List String := ["אמר", "ר'", "אבא", "בר", "ממל", "דכ\"ע", "הולך", "לאו", "כזכי", "ולא", "קשיא", "הא", "בבריא", "הא", "בשכיב", "מרע"]
def paragraph9 : List String := ["רב", "זביד", "אמר", "הא", "והא", "בשכיב", "מרע", "הא", "דאיתיה", "למקבל", "בשעת", "מתן", "מעות", "הא", "דליתיה", "למקבל", "בשעת", "מתן", "מעות"]
def paragraph10 : List String := ["רב", "פפא", "אמר", "הא", "והא", "בברי'", "הא", "דמית", "מקבל", "בחיי", "נותן", "הא", "דמית", "נותן", "בחיי", "מקבל"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev toRecipient (dyingGiver deliverIsAcquire : Bool) := dyingGiver || deliverIsAcquire
abbrev zevidToRecipient (dyingGiver recipientPresent : Bool) := dyingGiver && recipientPresent

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 1).take 4 = ["ר'", "אבא", "בר", "ממל"]) else
  if p = «rav-zevid» then decide ((words.drop 16).take 2 = ["רב", "זביד"]) else
  if p = «rav-pappa» then decide ((words.drop 35).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 5).take 11 = ["דכ\"ע", "הולך", "לאו", "כזכי", "ולא", "קשיא", "הא", "בבריא", "הא", "בשכיב", "מרע"]) ∧
    (toRecipient true false = true ∧ toRecipient false false = false ∧ toRecipient d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 23).take 6 = ["הא", "דאיתיה", "למקבל", "בשעת", "מתן", "מעות"]) ∧
    (zevidToRecipient true true = true ∧ zevidToRecipient true false = false ∧ zevidToRecipient false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DeliverIsNotAcquireForTheDying
