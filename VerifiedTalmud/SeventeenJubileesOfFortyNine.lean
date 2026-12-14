import VerifiedTalmud.Catalog
/-! 12b:7. Rabbi Yehuda counts a Jubilee cycle as forty-nine years and the Rabbis as fifty; over seventeen Jubilees the difference is one year each. Seventeen leftover years place it in the third year of the Sabbatical cycle, not at its start. -/
namespace Talmud.SeventeenJubileesOfFortyNine
open Catalog

def words : List String := ["ואי", "רבי", "יהודה", "אייתי", "שבסרי", "משבסרי", "יובלי", "שדי", "אהני", "הוה", "ליה", "בתלתא", "בשבוע"]

abbrev extraYears (jubilees : Nat) : Nat := jubilees * 50 - jubilees * 49

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 4 = ["ואי", "רבי", "יהודה", "אייתי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 4 = ["אייתי", "שבסרי", "משבסרי", "יובלי"]) ∧
    (extraYears 17 = 17) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 4 = ["הוה", "ליה", "בתלתא", "בשבוע"]) ∧
    (extraYears 17 % 7 = 3 ∧ (17 * 49 + extraYears 17) % 7 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeventeenJubileesOfFortyNine
