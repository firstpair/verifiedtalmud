import VerifiedTalmud.Catalog
/-! 55b:7–9. In the answer to the objection, Rabbi Yose son of Rabbi Yehuda’s eight cubits describe the wicket itself. Applying the ordinary gate figure to it would overstate its height by twelve cubits. For the two stated heights, a vertical clearance requirement in whole cubits can distinguish the ordinary gate from the wicket exactly from nine through twenty. The calculation concerns only height. -/
namespace Talmud.YoseAndTheHeightOfTheWickets
open Catalog

def paragraph7 : List String := ["גובהה", "מאי", "ת\"ש", "דתניא", "ר'", "יוסי", "בר'", "יהודה", "אומר", "שני", "פשפשין", "היו", "בבית", "החליפות", "וגובהן", "שמנה", "כדי", "להכשיר", "את", "העזרה", "כולה", "לאכילת", "קדשי", "קדשים", "ולשחיטת", "קדשים", "קלים"]
def paragraph8 : List String := ["מאי", "לאו", "דאיכא", "קמייהו", "שמונה", "לא", "דגבהו", "נינהו", "שמונה"]
def paragraph9 : List String := ["מיתיבי", "כל", "השערים", "שהיו", "שם", "גובהן", "עשרים", "אמה", "ורוחבן", "עשר", "אמה", "פשפשין", "שאני"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
def height (small : Bool) := if small then 8 else 20

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 5).take 3 = ["יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 9).take 7 = ["שני", "פשפשין", "היו", "בבית", "החליפות", "וגובהן", "שמנה"] ∧
     (words.drop 32).take 4 = ["לא", "דגבהו", "נינהו", "שמונה"] ∧
     (words.drop 37).take 7 = ["כל", "השערים", "שהיו", "שם", "גובהן", "עשרים", "אמה"]) ∧
    (height false - height true = 12 ∧ 2 * height true < height false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 41).take 8 = ["גובהן", "עשרים", "אמה", "ורוחבן", "עשר", "אמה", "פשפשין", "שאני"]) ∧
    ((height true < n ∧ n ≤ height false) ↔ 9 ≤ n ∧ n ≤ 20) := by
  refine ⟨by decide, ?_⟩
  simp [height] <;> omega

end Talmud.YoseAndTheHeightOfTheWickets
