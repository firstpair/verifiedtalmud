import VerifiedTalmud.Catalog
/-! 134a:14. A normalized scan of the entire paragraph counts exactly three repetitions of the seven-word introduction. The first distinguishing word after each introduction occurs at the indicated position. The check concerns textual structure alone. -/
namespace Talmud.AbayeThreeMaternalReports
open Catalog

def words : List String := ["ואמר", "אביי", "אמרה", "לי", "אם", "האי", "ינוקא", "דלא", "מעוי", "ליתו", "סליתא", "דאימיה", "ולישרקיה", "עילויה", "ומעוי", "ואמר", "אביי", "אמרה", "לי", "אם", "האי", "ינוקא", "דקטין", "לייתו", "לסילתא", "דאימיה", "ולישרקיה", "עילויה", "מקוטנא", "לאולמא", "ואי", "אלים", "מאולמא", "לקוטנא", "ואמר", "אביי", "אמרה", "לי", "אם", "האי", "ינוקא", "דסומק", "דאכתי", "לא", "איבלע", "ביה", "דמא]", "ליתרחו", "ליה", "עד", "דאיבלע", "ביה", "דמא", "ולימהלוה", "דירוק", "ואכתי", "לא", "נפל", "ביה", "דמיה", "ליתרחו", "עד", "דנפל", "ביה", "דמיה", "ולימהלוה"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 0).take 7).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 7 = ["ואמר", "אביי", "אמרה", "לי", "אם", "האי", "ינוקא"] ∧
     (words.drop 22).take 1 = ["דקטין"] ∧
     (words.drop 41).take 1 = ["דסומק"]) ∧
    (hits.length = 3 ∧ hits.headD 1 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 7).take 2 = ["דלא", "מעוי"] ∧
     (words.drop 22).take 1 = ["דקטין"] ∧
     (words.drop 41).take 1 = ["דסומק"]) ∧
    (hits.map (· + formula.length) = [7, 22, 41]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeThreeMaternalReports
