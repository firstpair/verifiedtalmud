import VerifiedTalmud.Catalog
/-! 3b:5–7. The flags mark a Canaanite father and a Canaanite mother. The child of a man of another nation and a Canaanite woman may be bought. Verse 0 is “of them may you buy”, verse 1 “of them may you take your bondmen forever”. Rabbi Akiva derives the permission from the first and reads the second as an obligation. -/
namespace Talmud.WhoseChildMayBeBoughtAsSlave
open Catalog

def paragraph5 : List String := ["דתניא", "מנין", "לאחד", "מן", "האומות", "שבא", "על", "הכנענית", "והוליד", "ממנה", "בן", "שאתה", "רשאי", "לקנותו", "בעבד", "ת\"ל", "(ויקרא", "כה,", "מה)", "וגם", "מבני", "התושבים", "הגרים", "עמכם", "מהם", "תקנו"]
def paragraph6 : List String := ["יכול", "אף", "הכנעני", "שבא", "על", "אחת", "מן", "האומות", "והוליד", "ממנה", "בן", "שאתה", "רשאי", "לקנותו", "בעבד", "ת\"ל", "(ויקרא", "כה,", "מה)", "אשר", "הולידו", "בארצכם", "מן", "הנולדים", "בארצכם", "ולא", "מן", "הגרים", "בארצכם"]
def paragraph7 : List String := ["ור\"ע", "ממהם", "תקנו", "נפקא", "לעולם", "בהם", "תעבודו", "למה", "לי", "לחובה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev mayBuy (fatherCanaanite motherCanaanite : Bool) : Bool := !fatherCanaanite && motherCanaanite
abbrev obligatory (verse : Nat) : Bool := verse == 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 55).take 1 = ["ור\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 11).take 4 = ["שאתה", "רשאי", "לקנותו", "בעבד"]) ∧
    (mayBuy false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 55).take 4 = ["ור\"ע", "ממהם", "תקנו", "נפקא"]) ∧
    (obligatory 1 = true ∧ obligatory 0 = false ∧ mayBuy true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoseChildMayBeBoughtAsSlave
