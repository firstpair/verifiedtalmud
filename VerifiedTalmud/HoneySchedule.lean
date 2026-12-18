import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 36a:8-11. Rabbi Yehoshua’s corrected instruction separates the first day from later days for kneading with honey.
MODEL: Compare only this timing instruction within a positive numbered festival interval.
-/
namespace Talmud.HoneySchedule
open Catalog

def test (v : Person) (day : Nat) := v=«rabbi-yehoshua-b-hananyah» ∧ 1<day

def attribution8 : List String := ["וסבר", "ר\"ע", "עיסה", "שנילושה", "ביין", "ושמן", "ודבש", "לא", "והתניא", "אין", "לשין", "עיסה", "בפסח", "ביין", "ושמן", "ודבש", "ואם", "לש", "רבן", "גמליאל", "אומר", "תשרף", "מיד", "וחכמים", "אומרים", "יאכל", "ואמר", "רבי", "עקיבא", "שבתי", "היתה", "אצל", "רבי", "אליעזר", "ורבי", "יהושע", "ולשתי", "להם", "עיסה", "ביין", "ושמן", "ודבש", "ולא", "אמרו", "לי", "דבר"]

def participant (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((attribution8.drop 18).take 2 = ["רבן", "גמליאל"]) else
  if p = «rabbi-akiva» then decide ((attribution8.drop 26).take 3 = ["ואמר", "רבי", "עקיבא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution8.drop 32).take 2 = ["רבי", "אליעזר"]) else
  false

theorem shift (d n : Nat) (h : 0<d) :
    (participant «rabban-gamliel» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((¬test «rabbi-yehoshua-b-hananyah» d ∧ test «rabbi-yehoshua-b-hananyah» (d+n)) ↔ d=1 ∧ 0<n) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

theorem interior (a b c : Nat) (h : a≤b) (k : b≤c) (p : test «rabbi-yehoshua-b-hananyah» a) :
    (participant «rabban-gamliel» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    (test «rabbi-yehoshua-b-hananyah» b ∧ test «rabbi-yehoshua-b-hananyah» c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> omega

end Talmud.HoneySchedule
