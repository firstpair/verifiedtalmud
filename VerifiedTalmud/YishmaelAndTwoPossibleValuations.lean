import VerifiedTalmud.Catalog
/-! 27a:2. If the two valuations coincide, the amount cannot identify which party supplied the basis for the assessment. If they differ, the two opinions are distinguishable. The absolute gap, computed by adding the two truncated differences, is unchanged by a common increment. This comparison does not assume which person has the higher value. -/
namespace Talmud.YishmaelAndTwoPossibleValuations
open Catalog

def words : List String := ["בא", "שור", "וקבלו", "בקרניו", "פלוגתא", "דר'", "ישמעאל", "בנו", "של", "יוחנן", "בן", "ברוקא", "ורבנן", "דתניא", "(שמות", "כא,", "ל)", "ונתן", "פדיון", "נפשו", "דמי", "ניזק", "ר'", "ישמעאל", "בנו", "של", "ר'", "יוחנן", "בן", "ברוקא", "אומר", "דמי", "מזיק"]

def ransom (owner : Bool) (harmed responsible : Nat) := if owner then responsible else harmed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yohanan-b-berokah» then decide ((words.drop 6).take 6 = ["ישמעאל", "בנו", "של", "יוחנן", "בן", "ברוקא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 17).take 3 = ["ונתן", "פדיון", "נפשו"] ∧
     (words.drop 20).take 2 = ["דמי", "ניזק"] ∧
     (words.drop 30).take 3 = ["אומר", "דמי", "מזיק"]) ∧
    (Function.Injective (fun o => ransom o a b) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · intro h e; have : false = true := h e; contradiction
  · intro h x y e; cases x <;> cases y <;> simp [ransom] at * <;> grind

theorem consequence (x y d : Nat) :
    (inPassage «rabbi-yishmael-b-yohanan-b-berokah» = true ∧
     (words.drop 20).take 2 = ["דמי", "ניזק"] ∧
     (words.drop 6).take 3 = ["ישמעאל", "בנו", "של"] ∧
     (words.drop 31).take 2 = ["דמי", "מזיק"]) ∧
    (let gap := fun a b => ransom true a b - ransom false a b + (ransom false a b - ransom true a b); gap (x+d) (y+d) = gap x y) := by
  refine ⟨by decide, ?_⟩
  simp [ransom] <;> omega

end Talmud.YishmaelAndTwoPossibleValuations
