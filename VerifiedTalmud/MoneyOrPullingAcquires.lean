import VerifiedTalmud.Catalog
/-! 81b:9–10. The first flag marks one of the four periods. There the Torah rule that money acquires is kept. Outside those periods the decree makes pulling the act of acquisition. -/
namespace Talmud.MoneyOrPullingAcquires
open Catalog

def paragraph9 : List String := ["ורב", "אילא", "אמר", "ר'", "יוחנן", "בד'", "פרקים", "אלו", "העמידו", "חכמים", "דבריהן", "על", "דברי", "תורה", "דאמר", "רבי", "יוחנן", "דבר", "תורה", "מעות", "קונות"]
def paragraph10 : List String := ["ומפני", "מה", "אמרו", "משיכה", "קונה", "גזירה", "שמא", "יאמר", "לו", "נשרפו", "חיטיך", "בעלייה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev effective (period money pulled : Bool) := if period then money else pulled

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 1).take 1 = ["אילא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  false

theorem textualCase (m p : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 6 = ["העמידו", "חכמים", "דבריהן", "על", "דברי", "תורה"] ∧
     (words.drop 17).take 4 = ["דבר", "תורה", "מעות", "קונות"]) ∧
    (effective true m p = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

theorem consequence (m p : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 5 = ["ומפני", "מה", "אמרו", "משיכה", "קונה"]) ∧
    (effective false m p = p) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.MoneyOrPullingAcquires
