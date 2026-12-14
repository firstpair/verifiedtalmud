import VerifiedTalmud.Catalog
/-! 82b:2–3. Six; the list keeps the order in which he gives them. Twenty-four thousand, as the verse says. -/
namespace Talmud.SixMiraclesOfPinchas
open Catalog

def paragraph2 : List String := ["א\"ר", "יוחנן", "ששה", "נסים", "נעשו", "לו", "לפנחס", "אחד", "שהיה", "לו", "לזמרי", "לפרוש", "ולא", "פירש", "ואחד", "שהיה", "לו", "לדבר", "ולא", "דבר", "ואחד", "שכוון", "בזכרותו", "של", "איש", "ובנקבותה", "של", "אשה", "ואחד", "שלא", "נשמטו", "מן", "הרומח", "ואחד", "שבא", "מלאך", "והגביה", "את", "המשקוף", "ואחד", "שבא", "מלאך", "והשחית", "בעם"]
def paragraph3 : List String := ["בא", "וחבטן", "לפני", "המקום", "אמר", "לפניו", "רבש\"ע", "על", "אלו", "יפלו", "כ\"ד", "אלף", "מישראל", "שנאמר", "(במדבר", "כה,", "ט)", "ויהיו", "המתים", "במגפה", "ארבעה", "ועשרים", "אלף", "והיינו", "דכתיב", "(תהלים", "קו,", "ל)", "ויעמד", "פנחס", "ויפלל"]

def words : List String := paragraph2 ++ paragraph3
abbrev miracles : List String := ["Zimri did not withdraw", "Zimri did not cry out", "aimed at both", "they did not slip off", "angel raised the lintel", "angel struck the people"]
abbrev plagueDead (tens units : Nat) : Nat := (tens * 10 + units) * 1000

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  if p = «pinchas» then decide ((words.drop 73).take 1 = ["פנחס"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 2).take 5 = ["ששה", "נסים", "נעשו", "לו", "לפנחס"]) ∧
    (miracles.length = 6 ∧ miracles.head? = some "Zimri did not withdraw") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «pinchas» = true ∧
     (words.drop 61).take 6 = ["ויהיו", "המתים", "במגפה", "ארבעה", "ועשרים", "אלף"]) ∧
    (plagueDead 2 4 = 24000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixMiraclesOfPinchas
