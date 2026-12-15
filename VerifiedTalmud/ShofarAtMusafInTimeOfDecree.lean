import VerifiedTalmud.Catalog
/-! 32b:20–21. The first flag marks a time of a royal decree against the shofar, the second the principle that the zealous perform mitzvot early. Without the decree the zealous principle would put the shofar in the first, morning service. The flags are as before. Rabbi Yohanan says the mishna was taught at a time of a royal decree, when the shofar was moved to the additional service, so the second reader blows whatever the zealous principle suggests. -/
namespace Talmud.ShofarAtMusafInTimeOfDecree
open Catalog

def paragraph20 : List String := ["אלא", "מאי", "שנא", "הלל", "דבראשון", "משום", "דזריזין", "מקדימין", "למצות", "תקיעה", "נמי", "נעביד", "בראשון", "משום", "דזריזין", "מקדימין", "למצות"]
def paragraph21 : List String := ["אמר", "רבי", "יוחנן", "בשעת", "גזרת", "המלכות", "שנו:"]

def words : List String := paragraph20 ++ paragraph21
abbrev shofarReader (decreeTime zealousFirst : Bool) : String := if decreeTime then "second" else if zealousFirst then "first" else "second"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 8 = ["תקיעה", "נמי", "נעביד", "בראשון", "משום", "דזריזין", "מקדימין", "למצות"]) ∧
    (shofarReader false true = "first") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (z : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 20).take 4 = ["בשעת", "גזרת", "המלכות", "שנו:"]) ∧
    (shofarReader true z = "second" ∧ shofarReader true z ≠ shofarReader false true) := by
  refine ⟨by decide, ?_⟩
  cases z <;> decide

end Talmud.ShofarAtMusafInTimeOfDecree
