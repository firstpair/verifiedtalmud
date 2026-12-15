import VerifiedTalmud.Catalog
/-! 3b:10–12. Slaughtering outside and offering up outside are each a separate prohibition: two, so they are not a case of two karet with one prohibition. The flags mark that the Torah gave a warning and that it stated a punishment. By the verbal analogy, it never punishes without warning, so both must hold. -/
namespace Talmud.TwoKaretAndOneProhibition
open Catalog

def paragraph10 : List String := ["בעא", "מיניה", "ר'", "ירמיה", "מר'", "זירא", "ב'", "כריתות", "ולאו", "אחד", "מהו", "א\"ל", "שוחט", "והעלה", "קאמרת", "הני", "שני", "לאוין", "נינהו"]
def paragraph11 : List String := ["אי", "למאן", "דגמר", "מגז\"ש", "נאמר", "כאן", "הבאה", "ונאמר", "להלן", "הבאה"]
def paragraph12 : List String := ["מה", "להלן", "לא", "ענש", "אלא", "א\"כ", "הזהיר", "אף", "כאן", "לא", "ענש", "אא\"כ", "הזהיר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev separateProhibitions (slaughterOutside offerOutside : Nat) : Nat := slaughterOutside + offerOutside
abbrev punishable (warned karetStated : Bool) : Bool := warned && karetStated

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 3).take 1 = ["ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 5).take 1 = ["זירא"]) else
  false

theorem textualCase (s o : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 12).take 7 = ["שוחט", "והעלה", "קאמרת", "הני", "שני", "לאוין", "נינהו"]) ∧
    (s = 1 → o = 1 → separateProhibitions s o = 2) := by
  refine ⟨by decide, ?_⟩
  unfold separateProhibitions
  omega

theorem consequence (w k : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 29).take 7 = ["מה", "להלן", "לא", "ענש", "אלא", "א\"כ", "הזהיר"]) ∧
    (punishable w k = true ↔ w = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases k <;> decide

end Talmud.TwoKaretAndOneProhibition
