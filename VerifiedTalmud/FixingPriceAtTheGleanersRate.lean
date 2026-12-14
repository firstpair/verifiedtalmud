import VerifiedTalmud.Catalog
/-! 72b:13–14. Gleaned produce sells at four se’a to the sela and other produce at three. A gleaner can borrow from a fellow gleaner; a householder is ashamed to borrow gleaned produce. The first flag marks a gleaner, the second borrowing without shame. -/
namespace Talmud.FixingPriceAtTheGleanersRate
open Catalog

def paragraph13 : List String := ["היו", "לקוטות", "מארבע", "ולכל", "אדם", "משלש", "אין", "פוסקין", "עד", "שיצא", "השער", "ללוקט", "ולמוכר"]
def paragraph14 : List String := ["אמר", "רב", "נחמן", "פוסקין", "ללקוטות", "כשער", "הלקוטות", "א\"ל", "רבא", "לרב", "נחמן", "מ\"ש", "לוקט", "דאי", "לית", "ליה", "יזיף", "מלקוט", "חבריה", "בעל", "הבית", "נמי", "יזיף", "מלקוט", "א\"ל", "בעל", "הבית", "זילא", "ביה", "מילתא", "למיזף", "מלקוט", "איבעית", "אימא", "מאן", "דיהב", "זוזי", "לבעל", "הבית", "אפירי", "שפירי", "יהיב"]

def words : List String := paragraph13 ++ paragraph14
abbrev extraPerSela (gleanersRate generalRate : Nat) : Nat := gleanersRate - generalRate
abbrev mayFixAtGleanersRate (sellerIsGleaner canBorrowWithoutShame : Bool) := sellerIsGleaner && canBorrowWithoutShame

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 1 = ["נחמן"]) else
  if p = «rava» then decide ((words.drop 21).take 1 = ["רבא"]) else
  false

theorem textualCase (g o : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["היו", "לקוטות", "מארבע", "ולכל", "אדם", "משלש"]) ∧
    (g = 4 → o = 3 → extraPerSela g o = 1) := by
  refine ⟨by decide, ?_⟩
  unfold extraPerSela
  omega

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 38).take 7 = ["בעל", "הבית", "זילא", "ביה", "מילתא", "למיזף", "מלקוט"]) ∧
    (mayFixAtGleanersRate true true = true ∧ mayFixAtGleanersRate false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FixingPriceAtTheGleanersRate
