import VerifiedTalmud.Catalog
/-! 20a:17. Rabbi Yehuda reports that Rabbi Meir (written ר"מ, the project convention) used to say this. Rabbi Meir allows iron sulfate in the ink for all sacred writing; the exception, the scroll of the sotah, follows in the next paragraph, outside this range, and is the assumption of the second flag. -/
namespace Talmud.MeirsVitriolForAllWritings
open Catalog

def words : List String := ["תניא", "רבי", "יהודה", "אומר", "אומר", "היה", "ר\"מ", "לכל", "מטילין", "קנקנתום", "לתוך", "הדיו"]

abbrev reports (p : Person) : Option Person := if p = «rabbi-yehudah-b-ilai» then some «rabbi-meir» else none
abbrev addVitriol (meirView sotahScroll : Bool) : Bool := meirView && !sotahScroll

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-meir» then decide ((words.drop 4).take 3 = ["אומר", "היה", "ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 5 = ["רבי", "יהודה", "אומר", "אומר", "היה"]) ∧
    (reports «rabbi-yehudah-b-ilai» = some «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 4 = ["מטילין", "קנקנתום", "לתוך", "הדיו"]) ∧
    (addVitriol true false = true ∧ addVitriol m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MeirsVitriolForAllWritings
