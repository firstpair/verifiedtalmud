import VerifiedTalmud.Catalog
/-! 3a:15. The flags mark priestly and Levite families. Other families are obligated on other grounds and are outside this derivation. The result concerns the scope of this one derivation. -/
namespace Talmud.PriestlyFamiliesMegillah
open Catalog

def words : List String := ["והשתא", "דאמרת", "מדינה", "ומדינה", "ועיר", "ועיר", "לדרשה", "משפחה", "ומשפחה", "למאי", "אתא", "אמר", "רבי", "יוסי", "בר", "חנינא", "להביא", "משפחות", "כהונה", "ולויה", "שמבטלין", "עבודתן", "ובאין", "לשמוע", "מקרא", "מגילה"]

abbrev included (priest levite : Bool) := priest || levite

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 13).take 3 = ["יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (p l : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 16).take 10 = ["להביא", "משפחות", "כהונה", "ולויה", "שמבטלין", "עבודתן", "ובאין", "לשמוע", "מקרא", "מגילה"]) ∧
    (included p l = true ↔ p = true ∨ l = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence (p l : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 7).take 4 = ["משפחה", "ומשפחה", "למאי", "אתא"]) ∧
    (included p l = false ↔ p = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

end Talmud.PriestlyFamiliesMegillah
