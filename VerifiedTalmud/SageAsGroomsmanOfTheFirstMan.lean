import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 61a:18–19. The flags mark that the storehouse is narrow above and wide below; God built woman in the same way to bear a child. The shape needs both. The flags mark that the person is the greater one and that he attends the lesser as groomsman. The Torah teaches this conduct when both hold, and he should not feel slighted. -/
namespace Talmud.SageAsGroomsmanOfTheFirstMan
open Catalog

def paragraph18 : List String := ["דבר", "אחר", "ויבן", "אמר", "רב", "חסדא", "ואמרי", "לה", "במתניתא", "תנא", "מלמד", "שבנאה", "הקב\"ה", "לחוה", "כבנין", "אוצר", "מה", "אוצר", "זה", "קצר", "מלמעלה", "ורחב", "מלמטה", "כדי", "לקבל", "את", "הפירות", "אף", "אשה", "קצרה", "מלמעלה", "ורחבה", "מלמטה", "כדי", "לקבל", "את", "הולד"]
def paragraph19 : List String := ["ויביאה", "אל", "האדם", "א\"ר", "ירמיה", "בן", "אלעזר", "מלמד", "שנעשה", "הקב\"ה", "שושבין", "לאדם", "הראשון", "מכאן", "למדה", "תורה", "דרך", "ארץ", "שיחזור", "גדול", "עם", "קטן", "בשושבינות", "ואל", "ירע", "לו"]

def words : List String := paragraph18 ++ paragraph19
abbrev storehouseShape (narrowTop wideBottom : Bool) : Bool := narrowTop && wideBottom
abbrev greaterServesLesser (greater attends : Bool) : Bool := greater && attends

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["רב", "חסדא"]) else
  if p = «rebbi-jeremiah-b-eleazar» then decide ((words.drop 41).take 3 = ["ירמיה", "בן", "אלעזר"]) else
  false

theorem textualCase (n w : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 19).take 4 = ["קצר", "מלמעלה", "ורחב", "מלמטה"]) ∧
    (storehouseShape n w = true ↔ n = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

theorem consequence (g a : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 55).take 5 = ["שיחזור", "גדול", "עם", "קטן", "בשושבינות"]) ∧
    (greaterServesLesser g a = true ↔ g = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases a <;> decide

end Talmud.SageAsGroomsmanOfTheFirstMan
