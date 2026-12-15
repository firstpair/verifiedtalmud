import VerifiedTalmud.Catalog
/-! 90b:10–12. Under the tentative explanation, both pay the second settlement as debt. Only Ben Nannas also reserves the first settlement. Assume sufficient assets and all other conditions. Track only the amount before ordinary inheritance division. Require enough assets to cover both amounts. -/
namespace Talmud.TwoHouseholdsAfterSuccessiveDeaths
open Catalog

def paragraph10 : List String := ["ואחת", "בחייו", "ואחת", "במותו", "תנאי", "היא", "דתניא", "מתו", "אחת", "בחייו", "ואחת", "במותו", "בן", "ננס", "אומר", "יכולין", "בני", "הראשונה", "לומר", "לבני", "השניה", "בני", "בעלת", "חוב", "אתם", "טלו", "כתובת", "אמכם", "וצאו"]
def paragraph11 : List String := ["ר'", "עקיבא", "אומר", "כבר", "קפצה", "נחלה", "מלפני", "בני", "הראשונה", "ונפלה", "לפני", "בני", "השניה"]
def paragraph12 : List String := ["מאי", "לאו", "בהא", "קא", "מיפלגי", "דמר", "סבר", "אחת", "בחייו", "ואחת", "במותו", "יש", "להן", "כתובת", "בנין", "דכרין", "ומר", "סבר", "אחת", "בחייו", "ואחת", "במותו", "אין", "להן", "כתובת", "בנין", "דכרין"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev settlement (akiva : Bool) (estate second first : Nat) := (estate - second) - (if akiva then 0 else first)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 12).take 2 = ["בן", "ננס"]) else
  if p = «rabbi-akiva» then decide ((words.drop 29).take 2 = ["ר'", "עקיבא"]) else
  false

theorem textualCase (e s f : Nat) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 3 = ["בן", "ננס", "אומר"] ∧
     (words.drop 25).take 4 = ["טלו", "כתובת", "אמכם", "וצאו"] ∧
     (words.drop 29).take 6 = ["ר'", "עקיבא", "אומר", "כבר", "קפצה", "נחלה"] ∧
     (words.drop 42).take 5 = ["מאי", "לאו", "בהא", "קא", "מיפלגי"]) ∧
    (s + f ≤ e → settlement true e s f = settlement false e s f + f) := by
  refine ⟨by decide, ?_⟩
  simp [settlement]; omega

theorem consequence (e s f : Nat) :
    (inPassage «rabbi-shimon-b-nannas» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 53).take 5 = ["יש", "להן", "כתובת", "בנין", "דכרין"] ∧
     (words.drop 64).take 5 = ["אין", "להן", "כתובת", "בנין", "דכרין"]) ∧
    (s + f ≤ e → (settlement true e s f ≠ settlement false e s f ↔ 0 < f)) := by
  refine ⟨by decide, ?_⟩
  simp [settlement]; omega

end Talmud.TwoHouseholdsAfterSuccessiveDeaths
