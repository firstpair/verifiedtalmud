import VerifiedTalmud.Catalog
/-! 25b:1–2. The winner invites one companion for the pan, so two priests share one lottery. Compare this joint assignment with a hypothetical separate lottery for each service. The latter is a comparison case only. -/
namespace Talmud.SharingTheIncenseLottery
open Catalog

def paragraph1 : List String := ["תא", "שמע", "רבי", "יהודה", "אומר", "לא", "היה", "פייס", "למחתה", "אלא", "כהן", "שזכה", "בקטרת", "אומר", "לזה", "שעמו", "זכה", "עמי", "במחתה"]
def paragraph2 : List String := ["שאני", "מחתה", "וקטרת", "דחדא", "עבודה", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev lots (joint : Bool) : Nat := if joint then 1 else 2
abbrev participants : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 2).take 7 = ["רבי", "יהודה", "אומר", "לא", "היה", "פייס", "למחתה"] ∧
     (words.drop 10).take 9 = ["כהן", "שזכה", "בקטרת", "אומר", "לזה", "שעמו", "זכה", "עמי", "במחתה"]) ∧
    (participants - lots true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 6 = ["שאני", "מחתה", "וקטרת", "דחדא", "עבודה", "היא"]) ∧
    (lots j < participants ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.SharingTheIncenseLottery
