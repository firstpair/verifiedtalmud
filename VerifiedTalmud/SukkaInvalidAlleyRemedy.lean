import VerifiedTalmud.Catalog
/-! 2a:3–4. Heights are in cubits. Rabbi Yehuda, who validates it, disagrees with this anonymous ruling. A true flag marks a Torah law, such as sukka. A rabbinic law, such as the alley, is taught with its remedy. -/
namespace Talmud.SukkaInvalidAlleyRemedy
open Catalog

def paragraph3 : List String := ["גמ׳", "תנן", "התם", "סוכה", "שהיא", "גבוהה", "למעלה", "מעשרים", "אמה", "פסולה", "ורבי", "יהודה", "מכשיר", "מאי", "שנא", "גבי", "סוכה", "דתני", "פסולה", "וגבי", "מבוי", "תני", "תקנתא"]
def paragraph4 : List String := ["סוכה", "דאורייתא", "תני", "פסולה", "מבוי", "דרבנן", "תני", "תקנתא"]

def words : List String := paragraph3 ++ paragraph4
abbrev statesRemedy (biblical : Bool) := !biblical

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 3 = ["ורבי", "יהודה", "מכשיר"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 4 = ["למעלה", "מעשרים", "אמה", "פסולה"]) ∧
    (h > 20 → ¬ (h ≤ 20)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 8 = ["סוכה", "דאורייתא", "תני", "פסולה", "מבוי", "דרבנן", "תני", "תקנתא"]) ∧
    (statesRemedy b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SukkaInvalidAlleyRemedy
