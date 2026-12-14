import VerifiedTalmud.Catalog
/-! 46a:1. An act was done with her that makes her like an orphan in her father’s lifetime: she was married and her father let it stand. The first flag is the marriage, the second the father’s acquiescence. No. Without the act that makes her like an orphan in her father’s lifetime, the reason given for Rav Huna does not apply. -/
namespace Talmud.OrphanInFathersLifetime
open Catalog

def words : List String := ["נראין", "דברי", "תלמיד", "אמר", "רבא", "מאי", "טעמא", "דרב", "הונא", "הואיל", "ונעשה", "בה", "מעשה", "יתומה", "בחיי", "האב"]

abbrev partakes (married fatherIgnored : Bool) : Bool := married && fatherIgnored

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 3 = ["אמר", "רבא", "מאי"]) else
  if p = «rav-huna» then decide ((words.drop 7).take 3 = ["דרב", "הונא", "הואיל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 9).take 7 = ["הואיל", "ונעשה", "בה", "מעשה", "יתומה", "בחיי", "האב"]) ∧
    (partakes true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 3 = ["נראין", "דברי", "תלמיד"]) ∧
    (partakes m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OrphanInFathersLifetime
