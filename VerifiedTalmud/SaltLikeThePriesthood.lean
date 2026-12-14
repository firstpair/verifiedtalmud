import VerifiedTalmud.Catalog
/-! 20a:1. “An everlasting covenant of salt” and “a covenant of an everlasting priesthood”: just as offerings are impossible without priesthood, so without salt. The flags mark the two. Rabbi Yehuda reads the covenant as stated of salt; Rabbi Shimon compares it to the priesthood. The Tannaim are Rabbi Yehuda bar Ilai and Rabbi Shimon bar Yoḥai. -/
namespace Talmud.SaltLikeThePriesthood
open Catalog

def words : List String := ["ברית", "אמורה", "במלח", "דברי", "ר'", "יהודה", "ר'", "שמעון", "אומר", "נאמר", "כאן", "ברית", "מלח", "עולם", "הוא", "ונאמר", "להלן", "(במדבר", "כה,", "יג)", "ברית", "כהונת", "עולם", "כשם", "שאי", "אפשר", "לקרבנות", "בלא", "כהונה", "כך", "אי", "אפשר", "לקרבנות", "בלא", "מלח"]

abbrev validOffering (priesthood salt : Bool) : Bool := priesthood && salt
abbrev comparesToPriesthood (sage : Person) : Bool := decide (sage = «shimon-bar-yochai»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 1 = ["יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 7).take 2 = ["שמעון", "אומר"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 23).take 6 = ["כשם", "שאי", "אפשר", "לקרבנות", "בלא", "כהונה"]) ∧
    (validOffering p s = true ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 3 = ["ברית", "אמורה", "במלח"]) ∧
    (comparesToPriesthood «shimon-bar-yochai» = true ∧ comparesToPriesthood «rabbi-yehudah-b-ilai» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaltLikeThePriesthood
