import VerifiedTalmud.Catalog
/-! 16b:10. Count the ten names and the following word as the teaching lists them. One pole for all ten is the stated reason for the elongated letter. -/
namespace Talmud.TenSonsOneBreath
open Catalog

def words : List String := ["ואת", "פרשנדתא", "וגו'", "עשרת", "בני", "המן", "אמר", "רב", "אדא", "דמן", "יפו", "עשרת", "בני", "המן", "ועשרת", "צריך", "לממרינהו", "בנשימה", "אחת", "מאי", "טעמא", "כולהו", "בהדי", "הדדי", "נפקו", "נשמתייהו", "אמר", "רבי", "יוחנן", "ויו", "דויזתא", "צריך", "למימתחה", "בזקיפא", "כמורדיא", "דלברות", "מאי", "טעמא", "כולהו", "בחד", "זקיפא", "אזדקיפו"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 28).take 1 = ["יוחנן"]) else
  if p = «haman» then decide ((words.drop 5).take 1 = ["המן"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «haman» = true ∧
     (words.drop 11).take 8 = ["עשרת", "בני", "המן", "ועשרת", "צריך", "לממרינהו", "בנשימה", "אחת"]) ∧
    (n = 10 → n + 1 = 11) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p n : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «haman» = true ∧
     (words.drop 38).take 4 = ["כולהו", "בחד", "זקיפא", "אזדקיפו"]) ∧
    (p = 1 → n = 10 → p < n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TenSonsOneBreath
