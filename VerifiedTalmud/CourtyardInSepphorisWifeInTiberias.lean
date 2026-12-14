import VerifiedTalmud.Catalog
/-! 77b:11–12. The first flag says the ruling follows Rabbi Oshaya, the second that she stands beside her house and courtyard. Ulla requires that she stand beside it; Rabbi Oshaya says she is divorced even if she is in Tiberias and the courtyard in Sepphoris. The first flag says the courtyard is guarded with her consent, the second that she stands beside it. Read as “as if inside her house”, the courtyard divorces her because it is guarded for her, wherever she stands. -/
namespace Talmud.CourtyardInSepphorisWifeInTiberias
open Catalog

def paragraph11 : List String := ["והיא", "בתוך", "ביתה:", "אמר", "עולא", "והוא", "שעומדת", "בצד", "ביתה", "ובצד", "חצרה", "ר'", "אושעיא", "אמר", "אפילו", "היא", "בטבריא", "וחצרה", "בציפורי", "היא", "בציפורי", "וחצרה", "בטבריא", "מגורשת"]
def paragraph12 : List String := ["והא", "היא", "בתוך", "ביתה", "ובתוך", "חצרה", "קתני", "ה\"ק", "והיא", "כמי", "שבתוך", "ביתה", "והיא", "כמי", "שבתוך", "חצרה", "דכיון", "דחצר", "משתמרת", "לדעתה", "היא", "מתגרשת"]

def words : List String := paragraph11 ++ paragraph12
abbrev divorced (followsOshaya beside : Bool) : Bool := beside || followsOshaya
abbrev courtyardWorks (guardedForHer beside : Bool) : Bool := guardedForHer

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 3).take 2 = ["אמר", "עולא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 11).take 3 = ["ר'", "אושעיא", "אמר"]) else
  false

theorem textualCase (o b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 3).take 8 = ["אמר", "עולא", "והוא", "שעומדת", "בצד", "ביתה", "ובצד", "חצרה"]) ∧
    (divorced o b = false ↔ o = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 40).take 6 = ["דכיון", "דחצר", "משתמרת", "לדעתה", "היא", "מתגרשת"]) ∧
    (courtyardWorks true b = true ∧ courtyardWorks false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.CourtyardInSepphorisWifeInTiberias
