import VerifiedTalmud.Catalog
/-! 73a:5. The flags mark a convert, a freed slave and a man of flawed priestly lineage. The teaching supports the statement of Rav Yehuda in the name of Rav. -/
namespace Talmud.PermittedToPriestsDaughter
open Catalog

def words : List String := ["אחד", "גר", "ואחד", "עבד", "משוחרר", "וחלל", "מותרין", "בכהנת", "מסייעא", "ליה", "לרב", "דאמר", "רב", "יהודה", "אמר", "רב", "לא", "הוזהרו", "כשירות", "להנשא", "לפסולים"]

abbrev listed (convert freed disqualified : Bool) := convert || freed || disqualified

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 12).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 10).take 1 = ["לרב"]) else
  false

theorem textualCase (a b c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 8 = ["אחד", "גר", "ואחד", "עבד", "משוחרר", "וחלל", "מותרין", "בכהנת"]) ∧
    (listed a b c = false ↔ a = false ∧ b = false ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

theorem consequence (b c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 5 = ["לא", "הוזהרו", "כשירות", "להנשא", "לפסולים"]) ∧
    (listed true b c = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.PermittedToPriestsDaughter
