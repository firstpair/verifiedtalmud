import VerifiedTalmud.Catalog
/-! 9b:8. Count only the three words of the invocation, excluding repetitions in Rabbi Abbahu’s exposition. Fix the fire consuming the offering. The other request concerns how observers understand the event. -/
namespace Talmud.TwoRequestsAtCarmel
open Catalog

def words : List String := ["(מלכים", "א", "יח,", "לז)", "ענני", "ה'", "ענני", "א\"ר", "אבהו", "למה", "אמר", "אליהו", "ענני", "ב'", "פעמים", "מלמד", "שאמר", "אליהו", "לפני", "הקב\"ה", "רבש\"ע", "ענני", "שתרד", "אש", "מן", "השמים", "ותאכל", "כל", "אשר", "על", "המזבח", "וענני", "שתסיח", "דעתם", "כדי", "שלא", "יאמרו", "מעשה", "כשפים", "הם", "שנאמר", "(מלכים", "א", "יח,", "לז)", "ואתה", "הסבות", "את", "לבם", "אחורנית:"]

abbrev opening := (words.drop 4).take 3
abbrev answered (fire mistakenForMagic : Bool) := fire && !mistakenForMagic

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 8).take 1 = ["אבהו"]) else
  if p = «elijah» then decide ((words.drop 11).take 1 = ["אליהו"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 4).take 3 = ["ענני", "ה'", "ענני"] ∧
     (words.drop 9).take 6 = ["למה", "אמר", "אליהו", "ענני", "ב'", "פעמים"]) ∧
    (opening.count "ענני" = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 21).take 10 = ["ענני", "שתרד", "אש", "מן", "השמים", "ותאכל", "כל", "אשר", "על", "המזבח"] ∧
     (words.drop 31).take 9 = ["וענני", "שתסיח", "דעתם", "כדי", "שלא", "יאמרו", "מעשה", "כשפים", "הם"]) ∧
    (answered true m = false ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoRequestsAtCarmel
