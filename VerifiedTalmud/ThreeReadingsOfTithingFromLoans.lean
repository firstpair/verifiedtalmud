import VerifiedTalmud.Catalog
/-! 30a:9–10. Code Rav’s reading (associates of the priest or Levite) as one, Shmuel’s (conferring ownership through another) as two, and Ulla’s (the view of Rabbi Yose that one who cannot acquire is treated as acquiring) as three. The first flag marks a condition the mishna states explicitly, the second a reading that rests on a lone opinion. Neither associates nor conferring is stated in the mishna, and Ulla’s reading rests on Rabbi Yose alone, so each reading is rejected by the others on one of these grounds. -/
namespace Talmud.ThreeReadingsOfTithingFromLoans
open Catalog

def paragraph9 : List String := ["אמר", "רב", "במכרי", "כהונה", "ולויה", "ושמואל", "אמר", "במזכה", "להם", "ע\"י", "אחרים", "עולא", "אמר", "הא", "מני", "ר'", "יוסי", "היא", "דאמר", "עשו", "את", "שאינו", "זוכה", "כזוכה"]
def paragraph10 : List String := ["כולהו", "כרב", "לא", "אמרי", "במכרי", "לא", "קתני", "כשמואל", "לא", "קאמרי", "במזכה", "לא", "קתני", "כעולא", "נמי", "לא", "אמרי", "כיחידאה", "לא", "מוקמינן"]

def words : List String := paragraph9 ++ paragraph10
abbrev basis (p : Person) : Nat := if p = «rav» then 1 else if p = «shmuel-(amora)» then 2 else if p = «ulla» then 3 else 0
abbrev kept (mishnaStatesIt soloView : Bool) := mishnaStatesIt && !soloView

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 3 = ["אמר", "רב", "במכרי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 5).take 2 = ["ושמואל", "אמר"]) else
  if p = «ulla» then decide ((words.drop 11).take 4 = ["עולא", "אמר", "הא", "מני"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 3 = ["ר'", "יוסי", "היא"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 19).take 5 = ["עשו", "את", "שאינו", "זוכה", "כזוכה"]) ∧
    (basis «rav» = 1 ∧ basis «shmuel-(amora)» = 2 ∧ basis «ulla» = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ulla» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 41).take 3 = ["כיחידאה", "לא", "מוקמינן"]) ∧
    (kept m true = false ∧ kept true false = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ThreeReadingsOfTithingFromLoans
