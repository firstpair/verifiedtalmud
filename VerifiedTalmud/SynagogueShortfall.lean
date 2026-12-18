import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SynagogueShortfall
open Catalog
set_option autoImplicit false

def complete (p : Person) (n : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (n<10 ∧ 10≤n+1)

def attribution3 : List String := ["גופא", "אמר", "רב", "יהודה", "אמר", "שמואל", "כל", "המשחרר", "עבדו", "עובר", "בעשה", "שנאמר", "(ויקרא", "כה,", "מו)", "לעולם", "בהם", "תעבודו"]
def attribution5 : List String := ["ת\"ר", "לעולם", "בהם", "תעבודו", "רשות", "דברי", "רבי", "ישמעאל", "ר\"ע", "אומר", "חובה", "ודילמא", "ר\"א", "סבר", "לה", "כמאן", "דאמר", "רשות"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution3.drop 2).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution3.drop 5).take 1 = ["שמואל"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution5.drop 6).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-akiva» then decide ((attribution5.drop 8).take 1 = ["ר\"ע"]) else
  false

theorem count (n : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-akiva» = true) ∧
    (complete «rabbi-eliezer-b-hyrcanus» n ↔ n=9) := by
  refine ⟨by decide, ?_⟩
  unfold complete at *
  grind

theorem two (n : Nat) (h : complete «rabbi-eliezer-b-hyrcanus» (n+1)) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yishmael-b-elisha» = true ∧
     participant «rabbi-akiva» = true) ∧
    (¬ complete «rabbi-eliezer-b-hyrcanus» n ∧ n+2=10) := by
  refine ⟨by decide, ?_⟩
  unfold complete at *
  grind

end Talmud.SynagogueShortfall
