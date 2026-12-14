import VerifiedTalmud.Catalog
/-! 62a:19–21. So that he need not go far; Ben Azzai teaches the same. The first flag marks that habit. It is needed only for a corner; the second flag marks a corner. -/
namespace Talmud.RiseEarlyAndGoSoAsNotToGoFar
open Catalog

def paragraph19 : List String := ["רב", "אשי", "אמר", "אפילו", "תימא", "במקום", "לא", "נצרכה", "אלא", "לקרן", "זוית"]
def paragraph20 : List String := ["גופא", "אמר", "רב", "יהודה", "אמר", "רב", "לעולם", "ינהיג", "אדם", "את", "עצמו", "שחרית", "וערבית", "כדי", "שלא", "יהא", "צריך", "להתרחק"]
def paragraph21 : List String := ["תניא", "נמי", "הכי", "בן", "עזאי", "אומר", "השכם", "וצא", "הערב", "וצא", "כדי", "שלא", "תתרחק", "משמש", "ושב", "ואל", "תשב", "ותמשמש", "שכל", "היושב", "וממשמש", "אפי'", "עושין", "כשפים", "באספמיא", "באין", "עליו"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev mustGoFar (morningEvening corner : Bool) := !morningEvening && !corner

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 4 = ["אמר", "רב", "יהודה", "אמר"]) else
  if p = «rav» then decide ((words.drop 15).take 3 = ["אמר", "רב", "לעולם"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 32).take 3 = ["בן", "עזאי", "אומר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 17).take 12 = ["לעולם", "ינהיג", "אדם", "את", "עצמו", "שחרית", "וערבית", "כדי", "שלא", "יהא", "צריך", "להתרחק"]) ∧
    (mustGoFar true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 6).take 5 = ["לא", "נצרכה", "אלא", "לקרן", "זוית"]) ∧
    (mustGoFar m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RiseEarlyAndGoSoAsNotToGoFar
