import VerifiedTalmud.Catalog
/-! 6a:7. The two-word clause about redemption occurs first within the citation and again at the very end. The interpretation lies between the two copies. The question about a possible omission precedes the contrast with certainty, and both occur before Pappa’s alternative warrant. The explicit mention of those who left Egypt follows the first citation. -/
namespace Talmud.PappaAndTheScopeOfRedemption
open Catalog

def words : List String := ["מי", "דמי", "שעיר", "ר\"ח", "דלמא", "לא", "מייתו", "מצבור", "אבל", "הכא", "ודאי", "מייתו", "אלא", "טעמא", "דרב", "פפא", "מהכא", "דכתיב", "(דברים", "כא,", "ח)", "כפר", "לעמך", "ישראל", "אשר", "פדית", "ה'", "ראויה", "כפרה", "זו", "שתכפר", "על", "יוצאי", "מצרים", "מדכתיב", "אשר", "פדית"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 24).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 14).take 2 = ["דרב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 21).take 5 = ["כפר", "לעמך", "ישראל", "אשר", "פדית"] ∧
     (words.drop 27).take 3 = ["ראויה", "כפרה", "זו"] ∧
     (words.drop 34).take 3 = ["מדכתיב", "אשר", "פדית"]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 2 < 27 ∧ hits.getLast?.getD 0 + 2 = words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 5).take 2 = ["לא", "מייתו"] ∧
     (words.drop 10).take 2 = ["ודאי", "מייתו"] ∧
     (words.drop 30).take 4 = ["שתכפר", "על", "יוצאי", "מצרים"]) ∧
    (4 < 10 ∧ 10 < hits.headD 0 ∧ hits.headD 0 < 32) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PappaAndTheScopeOfRedemption
