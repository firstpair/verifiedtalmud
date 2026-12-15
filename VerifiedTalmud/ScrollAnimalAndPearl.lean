import VerifiedTalmud.Catalog
/-! 56b:1–2. View 0 is the Rabbis, view 1 Rabbi Yehuda. Item 0 is ordinary movable goods, 1 land, 2 slaves, 3 documents, 4 a scroll, animal or pearl, 5 consecrated property. Rabbi Yehuda frees item 4 from overcharging; the Rabbis do not. “Acquired from hand to hand” excludes land, which cannot be moved, under every view. -/
namespace Talmud.ScrollAnimalAndPearl
open Catalog

def paragraph1 : List String := ["קדשים", "שהוא", "חייב", "באחריותן", "יש", "להן", "אונאה", "ושאינו", "חייב", "באחריותן", "אין", "להן", "אונאה", "רבי", "יהודה", "אומר", "אף", "המוכר", "ס\"ת", "בהמה", "ומרגלית", "אין", "להם", "אונאה", "אמרו", "לו", "לא", "אמרו", "אלא", "את", "אלו:"]
def paragraph2 : List String := ["גמ׳", "מנהני", "מילי", "דתנו", "רבנן", "(ויקרא", "כה,", "יד)", "וכי", "תמכרו", "ממכר", "לעמיתך", "או", "קנה", "מיד", "עמיתך", "דבר", "הנקנה", "מיד", "ליד", "יצאו", "קרקעות", "שאינן", "מטלטלים", "יצאו", "עבדים", "שהוקשו", "לקרקעות", "יצאו", "שטרות", "דכתיב", "וכי", "תמכרו", "ממכר", "שגופו", "מכור", "וגופו", "קנוי", "יצאו", "שטרות", "שאין", "גופן", "מכור", "ואין", "גופן", "קנוי", "ואינן", "עומדין", "אלא", "לראיה", "שבהם"]

def words : List String := paragraph1 ++ paragraph2
abbrev ona (view item : Nat) : Bool := if item = 1 ∨ item = 2 ∨ item = 3 ∨ item = 5 then false else if item = 4 then decide (view = 0) else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 8 = ["אף", "המוכר", "ס\"ת", "בהמה", "ומרגלית", "אין", "להם", "אונאה"]) ∧
    (ona 1 4 = false ∧ ona 0 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 51).take 4 = ["יצאו", "קרקעות", "שאינן", "מטלטלים"]) ∧
    (ona v 1 = false) := by
  refine ⟨by decide, ?_⟩
  simp [ona]

end Talmud.ScrollAnimalAndPearl
