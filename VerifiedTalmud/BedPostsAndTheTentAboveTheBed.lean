import VerifiedTalmud.Catalog
/-! 11a:4–5. Posts counts the bed’s supports (two naklitin or four kinofot); the height is in handbreadths above the bed. A sheet over four posts makes a tent and is unfit; over two posts it is fit, unless the posts are ten handbreadths high. The Gemara answers that two posts are fixed compared with a canopy but not compared with four posts, so the sheet over them is no tent at any height below ten. -/
namespace Talmud.BedPostsAndTheTentAboveTheBed
open Catalog

def paragraph4 : List String := ["ת\"ש", "נקליטין", "שנים", "וקינופות", "ארבעה", "פירס", "על", "גבי", "קינופות", "פסולה", "על", "גבי", "נקליטין", "כשרה", "ובלבד", "שלא", "יהו", "נקליטין", "גבוהין", "מן", "המטה", "עשרה", "טפחים", "הא", "גבוהין", "מן", "המטה", "עשרה", "פסולה", "אע\"פ", "שאין", "לה", "גג"]
def paragraph5 : List String := ["שאני", "נקליטין", "דקביעי", "אי", "קביעי", "ליהוי", "כקינופות", "לגבי", "קינופות", "לא", "קביעי", "לגבי", "כילה", "קביעי"]

def words : List String := paragraph4 ++ paragraph5
abbrev fitUnder (posts heightAboveBed : Nat) : Bool := posts = 2 && decide (heightAboveBed < 10)

theorem textualCase  :
    ((words.drop 5).take 9 = ["פירס", "על", "גבי", "קינופות", "פסולה", "על", "גבי", "נקליטין", "כשרה"]) ∧
    (fitUnder 4 5 = false ∧ fitUnder 2 5 = true ∧ fitUnder 2 10 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Nat) :
    ((words.drop 40).take 7 = ["לגבי", "קינופות", "לא", "קביעי", "לגבי", "כילה", "קביעי"]) ∧
    (h < 10 → fitUnder 2 h = true) := by
  refine ⟨by decide, ?_⟩
  intro hh
  simp [fitUnder, hh]

end Talmud.BedPostsAndTheTentAboveTheBed
