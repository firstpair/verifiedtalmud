import VerifiedTalmud.Catalog
/-! 66b:1–4. Treat the proposed deviation in pinching as complete separation. Changing sprinkling instead leaves his permission intact. Assume the two clauses concern the same rite. Of the two candidates, only sprinkling depends on altar location. -/
namespace Talmud.ElazarAndTheChangedBirdRite
open Catalog

def paragraph1 : List String := ["גמ׳", "דשני", "במאי", "אילימא", "דשני", "במליקה", "נימא", "דלא", "כר'", "אלעזר", "בר'", "שמעון", "דאמר", "שמעתי", "שמבדילין", "בחטאת", "העוף"]
def paragraph2 : List String := ["ולא", "אוקימנא", "דלא", "כר'", "אלעזר", "בר'", "שמעון"]
def paragraph3 : List String := ["לא", "דשני", "בהזאה"]
def paragraph4 : List String := ["הכי", "נמי", "מסתברא", "מדקתני", "סיפא", "עשאה", "למעלה", "כמעשה", "כולן", "פסולה", "ואפילו", "כמעשה", "חטאת", "לשם", "חטאת", "דשני", "במאי", "אילימא", "דשני", "במליקה", "האמר", "מר", "מליקה", "בכל", "מקום", "במזבח", "כשירה", "אלא", "לאו", "דשני", "בהזאה", "ומדסיפא", "בהזאה", "רישא", "נמי", "בהזאה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev explains (sprinkling allowsSeparation : Bool) := sprinkling || !allowsSeparation
abbrev locationMatters (sprinkling : Bool) := sprinkling

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 8).take 4 = ["כר'", "אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 3).take 3 = ["אילימא", "דשני", "במליקה"] ∧
     (words.drop 13).take 4 = ["שמעתי", "שמבדילין", "בחטאת", "העוף"] ∧
     (words.drop 24).take 3 = ["לא", "דשני", "בהזאה"]) ∧
    (explains s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 49).take 5 = ["מליקה", "בכל", "מקום", "במזבח", "כשירה"] ∧
     (words.drop 58).take 5 = ["ומדסיפא", "בהזאה", "רישא", "נמי", "בהזאה"]) ∧
    ((explains s true && locationMatters s) = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ElazarAndTheChangedBirdRite
