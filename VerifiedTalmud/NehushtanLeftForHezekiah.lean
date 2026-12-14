import VerifiedTalmud.Catalog
/-! 6b:7. The flags say Asa and Jehoshaphat each reigned before Hezekiah. Two righteous kings who destroyed idols did not destroy the serpent that Moses made. The first flag says the serpent was treated as an idol, the second that the kings destroyed every idol. If both held, they would not have left it; so they left it for Hezekiah to receive credit, as the verse continues. -/
namespace Talmud.NehushtanLeftForHezekiah
open Catalog

def words : List String := ["דרש", "להן", "מקרא", "זה", "(מלכים", "ב", "יח,", "ד)", "וכתת", "נחש", "הנחשת", "אשר", "עשה", "משה", "כי", "עד", "הימים", "ההמה", "היו", "בני", "ישראל", "מקטרים", "לו", "ויקרא", "לו", "נחושתן", "אפשר", "בא", "אסא", "ולא", "ביערו", "בא", "יהושפט", "ולא", "ביערו", "והלא", "כל", "עבודה", "זרה", "שבעולם", "אסא", "ויהושפט", "ביערום"]

abbrev leftStanding (idol eradicatedAll : Bool) : Bool := !(idol && eradicatedAll)
abbrev kingsBefore (asaCame jehoshaphatCame : Bool) : Nat := (if asaCame then 1 else 0) + (if jehoshaphatCame then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 11).take 3 = ["אשר", "עשה", "משה"]) else
  if p = «asa» then decide ((words.drop 27).take 2 = ["בא", "אסא"]) else
  if p = «yehoshafat» then decide ((words.drop 31).take 2 = ["בא", "יהושפט"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «asa» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 26).take 9 = ["אפשר", "בא", "אסא", "ולא", "ביערו", "בא", "יהושפט", "ולא", "ביערו"]) ∧
    (kingsBefore true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i e : Bool) :
    (inPassage «moses» = true ∧
     inPassage «asa» = true ∧
     inPassage «yehoshafat» = true ∧
     (words.drop 35).take 8 = ["והלא", "כל", "עבודה", "זרה", "שבעולם", "אסא", "ויהושפט", "ביערום"]) ∧
    (leftStanding i e = false ↔ i = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> decide

end Talmud.NehushtanLeftForHezekiah
