import VerifiedTalmud.Catalog
/-! 37b:2–3. A zav becomes impure by three sightings as by three days; a zava does not. “As in the days of her infirmity shall she be impure” includes the man who has relations with her. The first flag marks her birth impurity, the second the relations. -/
namespace Talmud.ZavCountsSightingsAbayeOnTheHusband
open Catalog

def paragraph2 : List String := ["ואי", "כתב", "רחמנא", "בזבה", "משום", "דלא", "מטמיא", "בראיות", "כבימים", "אבל", "זב", "דמטמא", "בראיות", "כבימים", "אימא", "לא", "צריכא"]
def paragraph3 : List String := ["אמר", "אביי", "מנא", "אמינא", "לה", "דתניא", "(ויקרא", "יב,", "ב)", "דותה", "תטמא", "לרבות", "את", "בועלה"]

def words : List String := paragraph2 ++ paragraph3
abbrev impureBySightings (male : Bool) (sightings : Nat) : Bool := male && decide (3 ≤ sightings)
abbrev husbandImpure (birthImpurity relations : Bool) : Bool := birthImpurity && relations

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 18).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 5 = ["אבל", "זב", "דמטמא", "בראיות", "כבימים"]) ∧
    (impureBySightings true 3 = true ∧ impureBySightings false 3 = false ∧ impureBySightings true 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 26).take 5 = ["דותה", "תטמא", "לרבות", "את", "בועלה"]) ∧
    (husbandImpure true true = true ∧ husbandImpure b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ZavCountsSightingsAbayeOnTheHusband
