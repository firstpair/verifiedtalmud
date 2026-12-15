import VerifiedTalmud.Catalog
/-! 67a:11. Assume the mishna is read as Yehudah’s. Separate the Israelite marriage from Rabba bar bar Hana’s Egyptian lineage case. Restrict the domain to these four candidates. The limiting phrase sets aside Dimi and Ravin. -/
namespace Talmud.TheTwoPhrasesOnYehudahsReading
open Catalog

def words : List String := ["האי", "מאי", "אי", "אמרת", "בשלמא", "מתניתין", "רבי", "יהודה", "היא", "כל", "מקום", "דרישא", "לאתויי", "ישראל", "שנשא", "חללה", "ודרבה", "בר", "בר", "חנה", "איזו", "זו", "למעוטי", "דרב", "דימי", "ורבין"]

inductive Case where | israelite | rabba | dimi | ravin deriving DecidableEq
abbrev included (c : Case) := c ∈ [Case.israelite,.rabba]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 16).take 4 = ["ודרבה", "בר", "בר", "חנה"]) else
  if p = «rav-dimi» then decide ((words.drop 23).take 2 = ["דרב", "דימי"]) else
  if p = «ravin» then decide ((words.drop 25).take 1 = ["ורבין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 9).take 11 = ["כל", "מקום", "דרישא", "לאתויי", "ישראל", "שנשא", "חללה", "ודרבה", "בר", "בר", "חנה"]) ∧
    (included .israelite ∧ included .rabba) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Case) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «ravin» = true ∧
     (words.drop 20).take 6 = ["איזו", "זו", "למעוטי", "דרב", "דימי", "ורבין"]) ∧
    (¬ included c ↔ c = .dimi ∨ c = .ravin) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TheTwoPhrasesOnYehudahsReading
