import VerifiedTalmud.Catalog
/-! 75a:20. Compare the breast in Rabbi Abbahu’s reading with the demon in the alternative. Use explicit vowels for the two readings and project to letters in the Hebrew alphabet. Model the shared conclusion as two distinct taste observations in a sequence. One constant report for all observations would contradict either reading of multiplicity. -/
namespace Talmud.TwoReadingsOfTheTasteOfManna
open Catalog

def words : List String := ["(במדבר", "יא,", "ח)", "והיה", "טעמו", "כטעם", "לשד", "השמן", "א\"ר", "אבהו", "מה", "שד", "זה", "תינוק", "טועם", "בה", "כמה", "טעמים", "אף", "המן", "כל", "זמן", "שישראל", "אוכלין", "אותו", "מוצאין", "בו", "כמה", "טעמים", "א\"ד", "לשד", "ממש", "מה", "שד", "זה", "מתהפך", "לכמה", "גוונין", "אף", "המן", "מתהפך", "לכמה", "טעמים"]


def firstVocalization := "שַׁד"
def secondVocalization := "שֵׁד"
def consonants (s : String) := s.toList.filter (fun c => decide ('א' ≤ c ∧ c ≤ 'ת'))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 9).take 1 = ["אבהו"]) else
  false

theorem sameLetters :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 13).take 5 = ["תינוק", "טועם", "בה", "כמה", "טעמים"] ∧
     (words.drop 29).take 3 = ["א\"ד", "לשד", "ממש"]) ∧
    (firstVocalization ≠ secondVocalization ∧ consonants firstVocalization = consonants secondVocalization ∧ consonants firstVocalization = ['ש', 'ד']) := by
  refine ⟨by decide, ?_⟩
  decide

theorem sharedConclusion (flavor : Nat → String) (i j : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 25).take 4 = ["מוצאין", "בו", "כמה", "טעמים"] ∧
     (words.drop 35).take 3 = ["מתהפך", "לכמה", "גוונין"] ∧
     (words.drop 38).take 5 = ["אף", "המן", "מתהפך", "לכמה", "טעמים"]) ∧
    (flavor i ≠ flavor j → ¬ ∃ v, ∀ k, flavor k = v) := by
  refine ⟨by decide, ?_⟩
  rintro different ⟨v, same⟩
  exact different ((same i).trans (same j).symm)

end Talmud.TwoReadingsOfTheTasteOfManna
