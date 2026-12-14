import VerifiedTalmud.Catalog
/-! 79b:4. Number paper 0, cloth 1, parchment 2, hide 3 and dukhsustos 4. The first flag marks parchment rather than dukhsustos, the second writing on the hair side. Parchment on the hair side and dukhsustos on the flesh side are the changed cases. -/
namespace Talmud.MezuzahSurfaceSides
open Catalog

def words : List String := ["והתניא", "שינה", "פסול", "אמזוזה", "והתניא", "שינה", "בזה", "ובזה", "פסול", "אידי", "ואידי", "אמזוזה", "והא", "דכתבינהו", "אקלף", "במקום", "שיער", "אי", "נמי", "אדוכסוסטוס", "במקום", "בשר", "ואיבעית", "אימא", "שינה", "בזה", "ובזה", "תנאי", "היא", "דתניא", "שינה", "בזה", "ובזה", "פסול", "רבי", "אחא", "מכשיר", "משום", "רבי", "אחי", "בר", "חנינא", "ואמרי", "לה", "משום", "רבי", "יעקב", "בר'", "חנינא", "רב", "פפא", "אמר", "רב", "דאמר", "כתנא", "דבי", "מנשה", "דתנא", "דבי", "מנשה", "כתבה", "על", "הנייר", "ועל", "המטלית", "פסולה", "על", "הקלף", "ועל", "הגויל", "ועל", "דוכסוסטוס", "כשרה"]

abbrev sideValid (parchment hairSide : Bool) := parchment != hairSide

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 49).take 2 = ["רב", "פפא"]) else
  if p = «rav» then decide ((words.drop 51).take 3 = ["אמר", "רב", "דאמר"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav» = true ∧
     (words.drop 60).take 13 = ["כתבה", "על", "הנייר", "ועל", "המטלית", "פסולה", "על", "הקלף", "ועל", "הגויל", "ועל", "דוכסוסטוס", "כשרה"]) ∧
    (s < 5 → 2 ≤ s → s = 2 ∨ s = 3 ∨ s = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p h : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 8 = ["אקלף", "במקום", "שיער", "אי", "נמי", "אדוכסוסטוס", "במקום", "בשר"]) ∧
    (sideValid p h = false ↔ p = h) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

end Talmud.MezuzahSurfaceSides
