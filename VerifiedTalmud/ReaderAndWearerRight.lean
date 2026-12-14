import VerifiedTalmud.Catalog
/-! 34b:10–11. A true flag means the reader faces the wearer, so that the right of one is the left of the other. A true flag marks passages placed out of order. -/
namespace Talmud.ReaderAndWearerRight
open Catalog

def paragraph10 : List String := ["והתניא", "איפכא", "אמר", "אביי", "ל\"ק", "כאן", "מימינו", "של", "קורא", "כאן", "מימינו", "של", "מניח", "והקורא", "קורא", "כסדרן:"]
def paragraph11 : List String := ["אמר", "רב", "חננאל", "אמר", "רב", "החליף", "פרשיותיה", "פסולות", "אמר", "אביי", "לא", "אמרן"]

def words : List String := paragraph10 ++ paragraph11
abbrev sameSide (readerFacing : Bool) := !readerFacing
abbrev valid (switched : Bool) := !switched

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 3 = ["אמר", "אביי", "ל\"ק"]) else
  if p = «rav-chananel» then decide ((words.drop 18).take 1 = ["חננאל"]) else
  if p = «rav» then decide ((words.drop 19).take 3 = ["אמר", "רב", "החליף"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 8 = ["כאן", "מימינו", "של", "קורא", "כאן", "מימינו", "של", "מניח"]) ∧
    (sameSide f = false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 21).take 3 = ["החליף", "פרשיותיה", "פסולות"]) ∧
    (valid s = false ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ReaderAndWearerRight
