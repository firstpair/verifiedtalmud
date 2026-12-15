import VerifiedTalmud.Catalog
/-! 88b:9. Fix humility, regular study and absence of self-credit. Treat the two gestures as separate conditions. Given the preceding traits, test regular study and self-credit. This models the description without judging anyone’s destiny. -/
namespace Talmud.TheSagesLookToUllaBarAbba
open Catalog

def words : List String := ["שלחו", "מתם", "איזהו", "בן", "העולם", "הבא", "ענוותן", "ושפל", "ברך", "שייף", "עייל", "שייף", "ונפיק", "וגריס", "באורייתא", "תדירא", "ולא", "מחזיק", "טיבותא", "לנפשיה", "יהבו", "ביה", "רבנן", "עינייהון", "ברב", "עולא", "בר", "אבא:"]

abbrev portrait (humble bowsIn bowsOut regular claimsCredit : Bool) := humble && bowsIn && bowsOut && regular && !claimsCredit

def inPassage (p : Person) : Bool :=
  if p = «rav-ulla-b-abba» then decide ((words.drop 24).take 4 = ["ברב", "עולא", "בר", "אבא:"]) else
  false

theorem textualCase (i o : Bool) :
    (inPassage «rav-ulla-b-abba» = true ∧
     (words.drop 6).take 7 = ["ענוותן", "ושפל", "ברך", "שייף", "עייל", "שייף", "ונפיק"]) ∧
    (portrait true i o true false = true ↔ i = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem consequence (r c : Bool) :
    (inPassage «rav-ulla-b-abba» = true ∧
     (words.drop 13).take 7 = ["וגריס", "באורייתא", "תדירא", "ולא", "מחזיק", "טיבותא", "לנפשיה"] ∧
     (words.drop 20).take 8 = ["יהבו", "ביה", "רבנן", "עינייהון", "ברב", "עולא", "בר", "אבא:"]) ∧
    (portrait true true true r c = true ↔ r = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.TheSagesLookToUllaBarAbba
