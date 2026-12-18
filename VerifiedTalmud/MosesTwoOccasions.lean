import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8a:5. Both references to Moses our teacher follow the respective section headings. The second uses an abbreviated preposition. Merit precedes liability in the narratives. The maxim places liability first. -/
namespace Talmud.MosesTwoOccasions
open Catalog

def words : List String := ["אלא", "כדתניא", "ראויה", "פרשת", "נחלות", "שתיכתב", "על", "ידי", "משה", "רבינו", "אלא", "שזכו", "בנות", "צלפחד", "ונכתב", "על", "ידן", "ראויה", "היתה", "פרשת", "מקושש", "שתיכתב", "ע\"י", "משה", "רבינו", "אלא", "שנתחייב", "מקושש", "ונכתבה", "על", "ידו", "ללמדך", "שמגלגלין", "חובה", "ע\"י", "חייב", "וזכות", "על", "ידי", "זכאי"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 8).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 8).take 1 = ["משה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «zelophehad» then decide ((words.drop 12).take 2 = ["בנות", "צלפחד"]) else
  false

theorem textualCase  :
    (participant «zelophehad» = true) ∧
    ((inPassage «moses» = true ∧
     (words.drop 3).take 2 = ["פרשת", "נחלות"] ∧
     (words.drop 19).take 2 = ["פרשת", "מקושש"] ∧
     (words.drop 8).take 2 = ["משה", "רבינו"]) ∧
    (hits = [8, 23])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «zelophehad» = true) ∧
    ((inPassage «moses» = true ∧
     (words.drop 11).take 3 = ["שזכו", "בנות", "צלפחד"] ∧
     (words.drop 26).take 2 = ["שנתחייב", "מקושש"] ∧
     (words.drop 33).take 3 = ["חובה", "ע\"י", "חייב"] ∧
     (words.drop 36).take 4 = ["וזכות", "על", "ידי", "זכאי"]) ∧
    (hits.headD 0 < 11 ∧ 11 < hits.getLast?.getD 0 ∧ hits.getLast?.getD 0 < 26 ∧ 26 < 33 ∧ 33 < 36)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MosesTwoOccasions
