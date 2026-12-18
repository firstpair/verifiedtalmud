import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 11a:9. Restrict the count to the two adjacent readings in this paragraph. Rav Ashi introduces the second reading after the question about a great nation. -/
namespace Talmud.AshiTwoOpenings
open Catalog

def words : List String := ["רב", "מתנה", "אמר", "מהכא", "(דברים", "ד,", "ז)", "כי", "מי", "גוי", "גדול", "אשר", "לו", "אלהים", "קרובים", "אליו", "רב", "אשי", "אמר", "מהכא", "(דברים", "ד,", "לד)", "או", "הנסה", "אלהים", "וגו'"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 2).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 17).take 1 = ["אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 0).take 2 = ["רב", "מתנה"]) else
  false

theorem textualCase  :
    (participant «rav-matenah» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     (words.drop 0).take 4 = ["רב", "מתנה", "אמר", "מהכא"] ∧
     (words.drop 16).take 4 = ["רב", "אשי", "אמר", "מהכא"]) ∧
    (hits = [2, 18])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-matenah» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     (words.drop 7).take 4 = ["כי", "מי", "גוי", "גדול"] ∧
     (words.drop 16).take 2 = ["רב", "אשי"] ∧
     (words.drop 23).take 3 = ["או", "הנסה", "אלהים"]) ∧
    (hits.headD 0 < 7 ∧ 7 < 16 ∧ 16 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 < 23)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AshiTwoOpenings
