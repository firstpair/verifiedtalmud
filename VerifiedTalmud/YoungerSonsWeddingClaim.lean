import VerifiedTalmud.Catalog
/-! 139a:11–12. Both flags place the marriages after the father’s death, as Rav Yehuda explains. The claim fails. What the father gave them he gave. -/
namespace Talmud.YoungerSonsWeddingClaim
open Catalog

def paragraph11 : List String := ["נשאו", "גדולים", "ישאו", "קטנים:", "מאי", "קאמר"]
def paragraph12 : List String := ["אמר", "רב", "יהודה", "הכי", "קאמר", "נשאו", "גדולים", "לאחר", "מיתת", "אביהן", "ישאו", "קטנים", "לאחר", "מיתת", "אביהן", "אבל", "נשאו", "גדולים", "בחיי", "אביהן", "ואמרו", "קטנים", "לאחר", "מיתת", "אביהן", "הרי", "אנו", "נושאין", "כדרך", "שנשאתם", "אתם", "אין", "שומעין", "להן", "אלא", "מה", "שנתן", "להן", "אביהן", "נתן:"]

def words : List String := paragraph11 ++ paragraph12
abbrev claim (olderAfterDeath youngerAfterDeath : Bool) := olderAfterDeath && youngerAfterDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 1 = ["יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 11).take 10 = ["נשאו", "גדולים", "לאחר", "מיתת", "אביהן", "ישאו", "קטנים", "לאחר", "מיתת", "אביהן"]) ∧
    (claim a b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 5 = ["אבל", "נשאו", "גדולים", "בחיי", "אביהן"] ∧
     (words.drop 37).take 9 = ["אין", "שומעין", "להן", "אלא", "מה", "שנתן", "להן", "אביהן", "נתן:"]) ∧
    (claim false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.YoungerSonsWeddingClaim
