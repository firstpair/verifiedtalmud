import VerifiedTalmud.Catalog
/-! 18b:14–15. The number is the damage. Rav Yehuda requires full damage, Rabbi Elazar half; half of twice an amount equals the full amount. The number counts how often the animal did it; forewarning needs three times. The Gemara answers that the case is a single time, so the dispute cannot be about forewarning. -/
namespace Talmud.DungOnTheDough
open Catalog

def paragraph14 : List String := ["ת\"ש", "בהמה", "שהטילה", "גללים", "לעיסה", "רב", "יהודה", "אומר", "משלם", "נזק", "שלם", "ורבי", "אלעזר", "אומר", "חצי", "נזק", "מאי", "לאו", "כגון", "דעבד", "תלתא", "זימני", "ובהא", "קמיפלגי", "מר", "סבר", "יש", "העדאה", "ומר", "סבר", "אין", "העדאה"]
def paragraph15 : List String := ["לא", "בחד", "זימנא", "ובפלוגתא", "דסומכוס", "ורבנן", "קמיפלגי", "והא", "משונה", "הוא", "דדחיק", "ליה", "עלמא"]

def words : List String := paragraph14 ++ paragraph15
abbrev fullDamage (d : Nat) : Nat := d
abbrev halfDamage (d : Nat) : Nat := d / 2
abbrev forewarned (times : Nat) : Prop := 3 ≤ times

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["רב", "יהודה", "אומר"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 11).take 3 = ["ורבי", "אלעזר", "אומר"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 11 = ["רב", "יהודה", "אומר", "משלם", "נזק", "שלם", "ורבי", "אלעזר", "אומר", "חצי", "נזק"]) ∧
    (halfDamage (2 * d) = fullDamage d ∧ halfDamage d ≤ fullDamage d) := by
  refine ⟨by decide, ?_⟩
  unfold halfDamage fullDamage
  omega

theorem consequence (k : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 32).take 3 = ["לא", "בחד", "זימנא"]) ∧
    (k ≤ 1 → ¬ forewarned k) := by
  refine ⟨by decide, ?_⟩
  unfold forewarned
  omega

end Talmud.DungOnTheDough
