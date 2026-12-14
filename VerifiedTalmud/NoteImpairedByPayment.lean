import VerifiedTalmud.Catalog
/-! 42a:5–6. True stands for the view that the note is impaired, as Rav Sheshet son of Rav Idi said. Rav Pappi held the opposite. A true flag marks a payment made before witnesses without mention of the note. -/
namespace Talmud.NoteImpairedByPayment
open Catalog

def paragraph5 : List String := ["מאי", "הוי", "עלה", "רב", "פפי", "אמר", "לא", "איתרע", "שטרא", "רב", "ששת", "בריה", "דרב", "אידי", "אמר", "איתרע", "שטרא", "והלכתא", "איתרע", "שטרא"]
def paragraph6 : List String := ["והני", "מילי", "דפרעיה", "באפי", "סהדי", "ולא", "אידכר", "ליה", "שטרא", "אבל", "פרעיה", "בין", "דידיה", "לדידיה", "מיגו", "דיכול", "למימר", "לא", "היו", "דברים", "מעולם", "יכול", "נמי", "למימר", "סיטראי", "נינהו", "וכדאבימי", "בריה", "דר'", "אבהו"]

def words : List String := paragraph5 ++ paragraph6
abbrev impaired (beforeWitnesses : Bool) := beforeWitnesses

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 4).take 1 = ["פפי"]) else
  if p = «rav-sheshet-b-rav-idi» then decide ((words.drop 10).take 4 = ["ששת", "בריה", "דרב", "אידי"]) else
  if p = «avimi-b-abbahu» then decide ((words.drop 46).take 2 = ["וכדאבימי", "בריה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «avimi-b-abbahu» = true ∧
     (words.drop 17).take 3 = ["והלכתא", "איתרע", "שטרא"]) ∧
    ((v == true) = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-sheshet-b-rav-idi» = true ∧
     inPassage «avimi-b-abbahu» = true ∧
     (words.drop 20).take 5 = ["והני", "מילי", "דפרעיה", "באפי", "סהדי"] ∧
     (words.drop 29).take 5 = ["אבל", "פרעיה", "בין", "דידיה", "לדידיה"]) ∧
    (impaired w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.NoteImpairedByPayment
