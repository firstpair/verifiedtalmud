import VerifiedTalmud.Catalog
/-! 28b:1. Assume slaughter precedes sprinkling. Rabbi Akiva invokes loss of consecrated property, while the first view turns on immediate permission to drink wine. Count discrete instants starting at slaughter and ending just before sprinkling. Coincident events leave no interval. -/
namespace Talmud.AkivasEarlierAnnulmentCutoff
open Catalog

def words : List String := ["תנא", "דידן", "סבר", "כיון", "דאיזדריק", "עלה", "דם", "לאלתר", "שריא", "בחמרא", "והא", "לית", "לה", "ניוול", "ור\"ע", "סבר", "אפי'", "אישתחיטת", "בהמה", "אינו", "יכול", "להפר", "משום", "הפסד", "קדשים"]

abbrev barred (akiva : Bool) (slaughter sprinkle now : Nat) := (if akiva then slaughter else sprinkle) ≤ now

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 14).take 1 = ["ור\"ע"]) else
  false

theorem textualCase (s p t : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 7 = ["כיון", "דאיזדריק", "עלה", "דם", "לאלתר", "שריא", "בחמרא"] ∧
     (words.drop 17).take 8 = ["אישתחיטת", "בהמה", "אינו", "יכול", "להפר", "משום", "הפסד", "קדשים"]) ∧
    (s ≤ p → ((barred true s p t ∧ ¬ barred false s p t) ↔ s ≤ t ∧ t < p)) := by
  refine ⟨by decide, ?_⟩
  simp [barred]

theorem consequence (s p : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 4 = ["והא", "לית", "לה", "ניוול"] ∧
     (words.drop 22).take 3 = ["משום", "הפסד", "קדשים"]) ∧
    (s ≤ p → s + (p-s) = p ∧ (p-s = 0 ↔ p = s)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AkivasEarlierAnnulmentCutoff
