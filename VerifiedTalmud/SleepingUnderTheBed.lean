import VerifiedTalmud.Catalog
/-! 21b:3. The flag says whether it is made to be used for its height. It is made for its height, so it does not. -/
namespace Talmud.SleepingUnderTheBed
open Catalog

def words : List String := ["והרי", "מטה", "דיש", "בה", "כמה", "אגרופים", "ותנן", "ר'", "יהודה", "אומר", "נוהגים", "היינו", "שהיינו", "ישנים", "תחת", "המטה", "בפני", "הזקנים", "שאני", "מטה", "הואיל", "ולגבה", "עשויה", "שוורים", "נמי", "לגבן", "עשוים"]

abbrev tent2480 (madeForHeight : Bool) : Bool := !madeForHeight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 3 = ["ר'", "יהודה", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 12 = ["ותנן", "ר'", "יהודה", "אומר", "נוהגים", "היינו", "שהיינו", "ישנים", "תחת", "המטה", "בפני", "הזקנים"]) ∧
    (tent2480 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 5 = ["שאני", "מטה", "הואיל", "ולגבה", "עשויה"]) ∧
    (tent2480 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SleepingUnderTheBed
