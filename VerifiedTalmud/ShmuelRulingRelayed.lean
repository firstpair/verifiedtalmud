import VerifiedTalmud.Catalog
/-! 39b:17–18. Both versions preserve the six words from Judah through Yose. The two allocations lie between the initial ruling and the consultation with Rav Joseph. The response repeats the ruling. -/
namespace Talmud.ShmuelRulingRelayed
open Catalog

def paragraph17 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יוסי"]
def paragraph18 : List String := ["הנהו", "טייעי", "דאתו", "לציקוניא", "יהיב", "דיכרי", "לטבחי", "ישראל", "אמרו", "להו", "דמא", "ותרבא", "לדידן", "משכא", "ובישרא", "לדידכו", "שלחה", "רב", "טובי", "בר", "רב", "מתנה", "לקמיה", "דרב", "יוסף", "כי", "האי", "גוונא", "מאי", "שלח", "ליה", "הכי", "א\"ר", "יהודה", "אמר", "שמואל", "הלכה", "כרבי", "יוסי"]

def words : List String := paragraph17 ++ paragraph18
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 2).take 6).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 4).take 1 = ["שמואל"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 32).take 1 = ["יוסף"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 0).take 5 = ["אמר", "רב", "יהודה", "אמר", "שמואל"] ∧
     (words.drop 39).take 5 = ["הכי", "א\"ר", "יהודה", "אמר", "שמואל"]) ∧
    (hits = [2, 41]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 18).take 3 = ["דמא", "ותרבא", "לדידן"] ∧
     (words.drop 21).take 3 = ["משכא", "ובישרא", "לדידכו"] ∧
     (words.drop 31).take 2 = ["דרב", "יוסף"] ∧
     (words.drop 37).take 3 = ["שלח", "ליה", "הכי"]) ∧
    (hits.headD 0 + 6 ≤ 18 ∧ 18 < 21 ∧ 21 < 31 ∧ 31 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelRulingRelayed
