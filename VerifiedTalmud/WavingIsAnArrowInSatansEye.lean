import VerifiedTalmud.Catalog
/-! 38a:1. The flags mark taking the item and waving it. Waving does not hold back the mitzva, yet it halts harmful winds and dews; Rava says the same of the lulav. The flags mark moving the lulav and declaring the words aloud. He said “this is an arrow in Satan’s eye”, but the Gemara says it is not proper, since it provokes Satan. -/
namespace Talmud.WavingIsAnArrowInSatansEye
open Catalog

def words : List String := ["שירי", "מצוה", "מעכבין", "את", "הפורענות", "שהרי", "תנופה", "שירי", "מצוה", "היא", "ועוצרת", "רוחות", "וטללים", "רעים", "ואמר", "רבא", "וכן", "בלולב", "רב", "אחא", "בר", "יעקב", "ממטי", "ליה", "ומייתי", "ליה", "אמר", "דין", "גירא", "בעיניה", "דסטנא", "ולאו", "מלתא", "היא", "משום", "דאתי", "לאיגרויי", "ביה:"]

abbrev fulfilled (took waved : Bool) := took || (took && waved)
abbrev averts (took waved : Bool) := took && waved
abbrev proper (moves declares : Bool) := moves && !declares

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 18).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 10).take 4 = ["ועוצרת", "רוחות", "וטללים", "רעים"]) ∧
    (averts true true = true ∧ averts true false = false ∧ fulfilled true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 27).take 4 = ["דין", "גירא", "בעיניה", "דסטנא"]) ∧
    (proper m true = false ∧ proper true false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WavingIsAnArrowInSatansEye
