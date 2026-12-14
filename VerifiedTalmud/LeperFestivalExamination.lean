import VerifiedTalmud.Catalog
/-! 7b:2–4. The first flag marks a confirmed leper, the second the first baraita. The other baraita reverses the two. The first flag marks a confirmed leper; the second marks the view that he prefers the company of people to that of his wife. -/
namespace Talmud.LeperFestivalExamination
open Catalog

def paragraph2 : List String := ["אמר", "מר", "אמר", "רבי", "נראין", "דברי", "רבי", "יוסי", "במוחלט", "ודברי", "ר'", "מאיר", "במוסגר", "והתניא", "איפכא"]
def paragraph3 : List String := ["תנאי", "היא", "אליבא", "דרבי", "מר", "סבר", "צוותא", "דעלמא", "עדיף", "ליה"]
def paragraph4 : List String := ["ומר", "סבר", "צוותא", "דאשתו", "עדיפא", "ליה"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev favoured (sage : Person) (confirmed firstBaraita : Bool) : Bool := if firstBaraita then (if confirmed then decide (sage = «rabbi-yose-b-chalafta») else decide (sage = «rabbi-meir»)) else (if confirmed then decide (sage = «rabbi-meir») else decide (sage = «rabbi-yose-b-chalafta»))
abbrev examine (confirmed preferWorld : Bool) : Bool := !confirmed || preferWorld

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 2).take 2 = ["אמר", "רבי"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 1 = ["יוסי"]) else
  if p = «rabbi-meir» then decide ((words.drop 11).take 1 = ["מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 6 = ["נראין", "דברי", "רבי", "יוסי", "במוחלט", "ודברי"]) ∧
    (favoured «rabbi-yose-b-chalafta» true true = true ∧ favoured «rabbi-meir» false true = true ∧ favoured «rabbi-meir» true false = true ∧ favoured «rabbi-yose-b-chalafta» false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 19).take 6 = ["מר", "סבר", "צוותא", "דעלמא", "עדיף", "ליה"] ∧
     (words.drop 25).take 6 = ["ומר", "סבר", "צוותא", "דאשתו", "עדיפא", "ליה"]) ∧
    (examine true w = w ∧ examine false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.LeperFestivalExamination
