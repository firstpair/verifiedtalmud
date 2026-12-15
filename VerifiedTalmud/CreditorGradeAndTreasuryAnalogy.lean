import VerifiedTalmud.Catalog
/-! 7a:1–2. Represent intermediate by two and superior by three. Keep the proposed reading of Akiva hypothetical. The objection denies comparability because the parties differ in damages rights. Test this particular inference only. -/
namespace Talmud.CreditorGradeAndTreasuryAnalogy
open Catalog

def paragraph1 : List String := ["ובעל", "חוב", "בבינונית"]
def paragraph2 : List String := ["וכי", "תימא", "סבר", "ר\"ע", "כל", "בעל", "חוב", "נמי", "בעידית", "איכא", "למיפרך", "מה", "לבעל", "חוב", "שכן", "יפה", "כחו", "בנזקין", "תאמר", "בהקדש", "שהורע", "כחו", "בנזקין"]

def words : List String := paragraph1 ++ paragraph2
abbrev grade (hypothesis : Bool) : Nat := if hypothesis then 3 else 2
abbrev transfers (superior comparable : Bool) := superior && comparable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 6).take 1 = ["ר\"ע"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 3 = ["ובעל", "חוב", "בבינונית"] ∧
     (words.drop 3).take 9 = ["וכי", "תימא", "סבר", "ר\"ע", "כל", "בעל", "חוב", "נמי", "בעידית"]) ∧
    (grade h = 3 ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 14).take 12 = ["מה", "לבעל", "חוב", "שכן", "יפה", "כחו", "בנזקין", "תאמר", "בהקדש", "שהורע", "כחו", "בנזקין"]) ∧
    (transfers (decide (grade h = 3)) false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CreditorGradeAndTreasuryAnalogy
