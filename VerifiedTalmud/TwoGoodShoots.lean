import VerifiedTalmud.Catalog
/-! 63a:6. Index the two women in the order of the text. The statement speaks of two. No third name is listed. -/
namespace Talmud.TwoGoodShoots
open Catalog

def words : List String := ["ואמר", "ר'", "אלעזר", "מאי", "דכתיב", "(בראשית", "יב,", "ג)", "ונברכו", "בך", "כל", "משפחות", "האדמה", "אמר", "ליה", "הקב\"ה", "לאברהם", "שתי", "ברכות", "טובות", "יש", "לי", "להבריך", "בך", "רות", "המואביה", "ונעמה", "העמונית", "כל", "משפחות", "האדמה", "אפילו", "משפחות", "הדרות", "באדמה", "אין", "מתברכות", "אלא", "בשביל", "ישראל", "(בראשית", "יח,", "יח)", "כל", "גויי", "הארץ", "אפילו", "ספינות", "הבאות", "מגליא", "לאספמיא", "אינן", "מתברכות", "אלא", "בשביל", "ישראל"]

abbrev shoot (n : Nat) : Option Person := if n = 0 then some «ruth» else if n = 1 then some «naamah-the-ammonite» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  if p = «abraham» then decide ((words.drop 16).take 1 = ["לאברהם"]) else
  if p = «ruth» then decide ((words.drop 24).take 1 = ["רות"]) else
  if p = «naamah-the-ammonite» then decide ((words.drop 26).take 1 = ["ונעמה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abraham» = true ∧
     inPassage «ruth» = true ∧
     inPassage «naamah-the-ammonite» = true ∧
     (words.drop 24).take 4 = ["רות", "המואביה", "ונעמה", "העמונית"]) ∧
    (shoot 0 = some «ruth» ∧ shoot 1 = some «naamah-the-ammonite») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «abraham» = true ∧
     inPassage «ruth» = true ∧
     inPassage «naamah-the-ammonite» = true ∧
     (words.drop 17).take 7 = ["שתי", "ברכות", "טובות", "יש", "לי", "להבריך", "בך"]) ∧
    (shoot 0 ≠ shoot 1 ∧ shoot 2 = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoGoodShoots
