import VerifiedTalmud.Catalog
/-! 33b:10. Rabbi Meir follows Rabbi Eliezer, the Rabbis Rabbi Yehoshua, and Rabbi Yehuda Rabban Gamliel. ר״מ is Rabbi Meir; the Rabbis are not a catalog person and fall to the last case. Rabbi Yehuda follows Rabban Gamliel, while Rabbi Meir follows Rabbi Eliezer. -/
namespace Talmud.WhichTannaimTheFirstbornViewsFollow
open Catalog

def words : List String := ["ר\"מ", "כרבי", "אליעזר", "ורבנן", "כרבי", "יהושע", "ור'", "יהודה", "כרבן", "גמליאל"]

abbrev follows (p : Person) : Person := if p = «rabbi-meir» then «rabbi-eliezer-b-hyrcanus» else if p = «rabbi-yehudah-b-ilai» then «rabban-gamliel» else «rabbi-yehoshua-b-hananyah»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 0).take 1 = ["ר\"מ"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 1).take 2 = ["כרבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 4).take 2 = ["כרבי", "יהושע"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 1 = ["יהודה"]) else
  if p = «rabban-gamliel» then decide ((words.drop 8).take 2 = ["כרבן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 3).take 3 = ["ורבנן", "כרבי", "יהושע"]) ∧
    (follows «rabbi-meir» = «rabbi-eliezer-b-hyrcanus») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 8).take 2 = ["כרבן", "גמליאל"]) ∧
    (follows «rabbi-yehudah-b-ilai» = «rabban-gamliel» ∧ follows «rabbi-meir» ≠ «rabban-gamliel») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichTannaimTheFirstbornViewsFollow
