import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30a:18–20. Despair includes the specified case of dried stalks. In a court loan to a priest or Levite, death alone permits the presumption of tribal successors. Model the bar on lost credit as taking precedence. The answer on 30b:1 tests a case with only poor Samaritans available. Model their inclusion by Rabbi Aḥai and exclusion by Rabbi Eliezer ben Yaakov specifically for this arrangement. -/
namespace Talmud.CourtLoansAndThePoorOfTheWorld
open Catalog

def paragraph18 : List String := ["נתייאשו", "הבעלים", "אין", "מפריש", "עליהן", "לפי", "שאין", "מפרישין", "על", "האבוד:", "פשיטא", "לא", "צריכא", "דאקון", "מהו", "דתימא", "אקנתא", "מילתא", "היא", "קמ\"ל:"]
def paragraph19 : List String := ["תניא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "המלוה", "מעות", "את", "הכהן", "ואת", "הלוי", "בב\"ד", "ומתו", "מפריש", "עליהן", "בחזקת", "אותו", "השבט", "ואת", "העני", "בבית", "דין", "ומת", "מפריש", "עליו", "בחזקת", "עניי", "ישראל", "ר'", "אחי", "אומר", "בחזקת", "עניי", "עולם"]
def paragraph20 : List String := ["מאי", "בינייהו"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
def context30ap19 : List String := ["תניא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "המלוה", "מעות", "את", "הכהן", "ואת", "הלוי", "בב\"ד", "ומתו", "מפריש", "עליהן", "בחזקת", "אותו", "השבט", "ואת", "העני", "בבית", "דין", "ומת", "מפריש", "עליו", "בחזקת", "עניי", "ישראל", "ר'", "אחי", "אומר", "בחזקת", "עניי", "עולם"]
def context30bp1 : List String := ["איכא", "בינייהו", "עניי", "כותיים"]
inductive Successors where
  | tribe | localPoor | samaritanPoor | none
  deriving DecidableEq
def separate (world lost : Bool) : Successors → Bool
  | .tribe | .localPoor => !lost
  | .samaritanPoor => world && !lost
  | .none => false
def inPassage (p : Person) : Bool :=
  if p = «eliezer-ben-yaakov-loans» then decide ((context30ap19.drop 1).take 4 = ["ר'", "אליעזר", "בן", "יעקב"]) else
  if p = «rabbi-ahai-loans» then decide ((context30ap19.drop 29).take 2 = ["ר'", "אחי"]) else
  false

theorem textualCase (world : Bool) (x : Successors) :
    (inPassage «eliezer-ben-yaakov-loans» = true ∧
     (words.drop 0).take 5 = ["נתייאשו", "הבעלים", "אין", "מפריש", "עליהן"] ∧
     (words.drop 11).take 3 = ["לא", "צריכא", "דאקון"] ∧
     (words.drop 26).take 8 = ["המלוה", "מעות", "את", "הכהן", "ואת", "הלוי", "בב\"ד", "ומתו"] ∧
     (words.drop 36).take 3 = ["בחזקת", "אותו", "השבט"]) ∧
    (separate world true x = false ∧ separate world false .tribe = true) := by
  refine ⟨by decide, ?_⟩
  cases world <;> cases x <;> decide

theorem consequence (lost : Bool) (x : Successors) :
    (inPassage «eliezer-ben-yaakov-loans» = true ∧
     inPassage «rabbi-ahai-loans» = true ∧
     (words.drop 39).take 5 = ["ואת", "העני", "בבית", "דין", "ומת"] ∧
     (words.drop 46).take 3 = ["בחזקת", "עניי", "ישראל"] ∧
     (words.drop 52).take 3 = ["בחזקת", "עניי", "עולם"] ∧
     (words.drop 55).take 2 = ["מאי", "בינייהו"]) ∧
    (((context30bp1.drop 0).take 4 = ["איכא", "בינייהו", "עניי", "כותיים"]) ∧ (separate true lost x ≠ separate false lost x ↔ lost = false ∧ x = .samaritanPoor)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases lost <;> cases x <;> decide

end Talmud.CourtLoansAndThePoorOfTheWorld
