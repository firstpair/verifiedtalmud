import VerifiedTalmud.Catalog
/-! 13b:5–6. The flags mark a private sale and a merchant of Tiberias. They were stringent and did not sell at all. -/
namespace Talmud.TiberiasMerchantsOnTheIntermediateDays
open Catalog

def paragraph5 : List String := ["מוכרי", "פירות", "כסות", "וכלים", "מוכרין", "בצנעה", "וכו':", "אבעיא", "להו", "הן", "החמירו", "על", "עצמן", "דלא", "הוו", "עבדי", "כלל", "או", "דלמא", "דהוו", "עבדי", "בצנעה"]
def paragraph6 : List String := ["ת\"ש", "מוכרי", "פירות", "כסות", "וכלים", "מוכרין", "בצנעה", "לצורך", "המועד", "ר'", "יוסי", "אומר", "תגרי", "טבריא", "הן", "החמירו", "על", "עצמן", "שלא", "יהו", "מוכרין", "כל", "עיקר", "צדי", "חיות", "ועופות", "ודגים", "צדין", "בצנעה", "לצורך", "המועד", "רבי", "יוסי", "אומר", "צדי", "עכו", "הן", "החמירו", "על", "עצמן", "שלא", "יהו", "צדין", "כל", "עיקר", "דשושי", "חילקא", "טרגיס", "וטיסני", "דוששין", "בצנעה", "לצורך", "המועד", "ר'", "יוסי", "אומר", "דשושי", "ציפורי", "הן", "החמירו", "על", "עצמן", "שלא", "יהו", "דוששין", "כל", "עיקר"]

def words : List String := paragraph5 ++ paragraph6
abbrev sells (privately tiberiasMerchant : Bool) : Bool := privately && !tiberiasMerchant

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 32).take 1 = ["יוסי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 4 = ["דלמא", "דהוו", "עבדי", "בצנעה"]) ∧
    (sells p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 34).take 11 = ["תגרי", "טבריא", "הן", "החמירו", "על", "עצמן", "שלא", "יהו", "מוכרין", "כל", "עיקר"]) ∧
    (sells p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TiberiasMerchantsOnTheIntermediateDays
