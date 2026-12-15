import VerifiedTalmud.Catalog
/-! 35b:2–3. View 0 is Rabbi Meir (ר"מ), who exempts dough of second tithe from ḥalla; view 1 is the Rabbis, who obligate it. Ordinary dough is obligated on both views. The first flag marks that ḥalla and matza share the same source, the second that “your dough” is written twice. The doubled word gives dough its own rule, so the dispute need not extend to matza. -/
namespace Talmud.DoughOfSecondTitheAndHalla
open Catalog

def paragraph2 : List String := ["לימא", "מסייע", "ליה", "עיסה", "של", "מעשר", "שני", "פטורה", "מן", "החלה", "דברי", "ר\"מ", "וחכמים", "אומרים", "חייבת", "בחלה", "לימא", "מסייע", "ליה", "היא", "היא"]
def paragraph3 : List String := ["אלא", "מדבהא", "פליגי", "בהא", "נמי", "פליגי", "או", "דלמא", "שאני", "עיסה", "דאמר", "קרא", "(במדבר", "טו,", "כ)", "עריסותיכם", "עריסותיכם", "תרי", "זימני:"]

def words : List String := paragraph2 ++ paragraph3
abbrev hallaDue (view : Nat) (secondTithe : Bool) : Bool := !secondTithe || decide (view = 1)
abbrev disputeExtends (sameSource doubledWord : Bool) : Bool := sameSource && !doubledWord

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 10).take 2 = ["דברי", "ר\"מ"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 7 = ["עיסה", "של", "מעשר", "שני", "פטורה", "מן", "החלה"]) ∧
    (hallaDue 0 t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 36).take 3 = ["עריסותיכם", "עריסותיכם", "תרי"]) ∧
    (disputeExtends s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DoughOfSecondTitheAndHalla
