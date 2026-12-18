import VerifiedTalmud.Catalog
/-! 16b:15. In the teaching of Beit Shammai, true denotes life and false Gehenna. Only immediate seals described here are recorded. The middle group also descends. Leave its eventual fate open at this page break. -/
namespace Talmud.ThreeClassesAndTwoImmediateSeals
open Catalog

def words : List String := ["תניא", "ב\"ש", "אומרים", "ג'", "כתות", "הן", "ליום", "הדין", "אחת", "של", "צדיקים", "גמורין", "ואחת", "של", "רשעים", "גמורין", "ואחת", "של", "בינוניים", "צדיקים", "גמורין", "נכתבין", "ונחתמין", "לאלתר", "לחיי", "עולם", "רשעים", "גמורין", "נכתבין", "ונחתמין", "לאלתר", "לגיהנם", "שנאמר", "(דניאל", "יב,", "ב)", "ורבים", "מישני", "אדמת", "עפר", "יקיצו", "אלה", "לחיי", "עולם", "ואלה", "לחרפות", "לדראון", "עולם", "בינוניים", "יורדין", "לגיהנם"]

inductive Class1275 where
  | righteous | wicked | middle
  deriving DecidableEq
open Class1275
abbrev seal1275 (c : Class1275) : Option Bool := match c with
  | righteous => some true
  | wicked => some false
  | middle => none
abbrev gehenna1275 (c : Class1275) := c ≠ righteous

theorem textualCase  :
    ((words.drop 19).take 7 = ["צדיקים", "גמורין", "נכתבין", "ונחתמין", "לאלתר", "לחיי", "עולם"] ∧
     (words.drop 26).take 6 = ["רשעים", "גמורין", "נכתבין", "ונחתמין", "לאלתר", "לגיהנם"]) ∧
    (seal1275 righteous = some true ∧ seal1275 wicked = some false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Class1275) :
    ((words.drop 48).take 3 = ["בינוניים", "יורדין", "לגיהנם"]) ∧
    ((gehenna1275 c ∧ seal1275 c ≠ some false) ↔ c = middle) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThreeClassesAndTwoImmediateSeals
