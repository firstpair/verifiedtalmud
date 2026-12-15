import VerifiedTalmud.Catalog
/-! 146a:12. Rav Yehuda, citing Rav, tells of new wine, new oil and new linen garments: three kinds. The flags mark that the man sent the gifts and that he lodges a claim for them. If he claims, his claim is heard; both are required. -/
namespace Talmud.NewWineAtShavuot
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "מעשה", "באדם", "אחד", "ששגר", "לבית", "חמיו", "יין", "חדש", "ושמן", "חדש", "וכלי", "פשתן", "חדש", "בעצרת", "מאי", "קא", "משמע", "לן", "איבעית", "אימא", "חשיבותא", "דארץ", "ישראל", "קמ\"ל", "ואיבעית", "אימא", "דאי", "טעין", "טענתיה", "טענה"]

abbrev newGifts (wine oil linen : Nat) : Nat := wine + oil + linen
abbrev claimHeard (sentGifts claims : Bool) : Bool := sentGifts && claims

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase (w o l : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 8 = ["יין", "חדש", "ושמן", "חדש", "וכלי", "פשתן", "חדש", "בעצרת"]) ∧
    (w = 1 → o = 1 → l = 1 → newGifts w o l = 3) := by
  refine ⟨by decide, ?_⟩
  unfold newGifts
  omega

theorem consequence (s c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 31).take 4 = ["דאי", "טעין", "טענתיה", "טענה"]) ∧
    (claimHeard s c = true ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

end Talmud.NewWineAtShavuot
