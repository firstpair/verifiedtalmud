import VerifiedTalmud.Catalog
/-! 14b:11. Rabbi Shimon (of the mishna, taken as Rabbi Shimon bar Yoḥai) permits it. The flags mark his view and grain usable today. Wheat for cookies, barley for an animal and lentils for a crushed dish each count once, three in all. -/
namespace Talmud.ShimonPermitsSendingGrain
open Catalog

def words : List String := ["רבי", "שמעון", "מתיר", "בתבואה:", "תניא", "רבי", "שמעון", "מתיר", "בתבואה", "כגון", "חטין", "לעשות", "מהן", "לודיות", "שעורים", "ליתן", "לפני", "בהמתו", "עדשים", "לעשות", "מהן", "רסיסין:"]

abbrev permitsGrain (shimonView usableToday : Bool) : Bool := shimonView || usableToday
abbrev examples (a b c : Nat) : Nat := a + b + c
abbrev sage : Person := «shimon-bar-yochai»

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 4 = ["רבי", "שמעון", "מתיר", "בתבואה"]) ∧
    (sage = «shimon-bar-yochai» ∧ permitsGrain true false = true ∧ permitsGrain false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 5 = ["כגון", "חטין", "לעשות", "מהן", "לודיות"]) ∧
    (a = 1 → b = 1 → c = 1 → examples a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold examples
  omega

end Talmud.ShimonPermitsSendingGrain
