import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RefusalStages
open Catalog
set_option autoImplicit false

def refuse (p : Person) (t h d : Nat) := p=«rabbi-meir» ∧ t<h ∨ p=«rabbi-yehudah-b-ilai» ∧ t<d

def attribution9 : List String := ["גמ׳", "אמר", "רב", "יהודה", "אמר", "רב", "זו", "דברי", "ר\"מ", "אבל", "חכמים", "אומרים", "יש", "מיאון", "במקום", "חליצה", "דתניא", "עד", "מתי", "הבת", "ממאנת", "עד", "שתביא", "שתי", "שערות", "דברי", "ר\"מ", "ר'", "יהודה", "אומר", "עד", "שירבה", "השחור", "על", "הלבן:"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution9.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((attribution9.drop 4).take 3 = ["אמר", "רב", "זו"]) else
  false

theorem interval (t h d : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true) ∧
    ((refuse «rabbi-yehudah-b-ilai» t h d ∧ ¬refuse «rabbi-meir» t h d) ↔ h≤t ∧ t<d) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold refuse at *
  grind

theorem coexist (t h d : Nat) (x : refuse «rabbi-meir» t h d) (y : h≤d) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true) ∧
    (refuse «rabbi-yehudah-b-ilai» t h d ∧ (¬ refuse «rabbi-yehudah-b-ilai» h h d ↔ h=d)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold refuse at *
  grind

end Talmud.RefusalStages
