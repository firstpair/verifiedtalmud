import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MyrtleSupply
open Catalog
set_option autoImplicit false

def supply (p : Person) (whole cut : Nat) :=
  3 ≤ whole + cut ∧ (p = «rabbi-tarfon» ∨ 1 ≤ whole)

def attribution2 : List String := ["מתני׳", "ר'", "ישמעאל", "אומר", "שלשה", "הדסים", "ושתי", "ערבות", "לולב", "אחד", "ואתרוג", "אחד", "אפילו", "שנים", "קטומים", "ואחד", "אינו", "קטום", "ר'", "טרפון", "אומר", "אפי'", "שלשתן", "קטומים", "ר\"ע", "אומר", "כשם", "שלולב", "אחד", "ואתרוג", "אחד", "כך", "הדס", "אחד", "וערבה", "אחת:"]
def attribution4 : List String := ["אמר", "לו", "ר'", "אליעזר", "יכול", "יהא", "אתרוג", "עמהן", "באגודה", "אחת", "אמרת", "וכי", "נאמר", "פרי", "עץ", "הדר", "וכפת", "תמרים", "והלא", "לא", "נאמר", "אלא", "כפת", "ומנין", "שמעכבין", "זה", "את", "זה", "ת\"ל", "ולקחתם", "שתהא", "לקיחה", "תמה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution2.drop 24).take 1 = ["ר\"ע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution4.drop 2).take 2 = ["ר'", "אליעזר"]) else
  false

theorem shortage (whole cut : Nat) :
    (participant «rabbi-akiva» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((supply «rabbi-tarfon» whole cut ∧ ¬supply «rabbi-yishmael-b-elisha» whole cut) ↔
    whole = 0 ∧ 3 ≤ cut) := by
  refine ⟨by decide, ?_⟩
  simp [supply, show «rabbi-yishmael-b-elisha» ≠ «rabbi-tarfon» by decide]
  omega

theorem conversion (whole cut : Nat) :
    (participant «rabbi-akiva» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true) ∧
    ((supply «rabbi-yishmael-b-elisha» (whole+1) cut ∧
    ¬supply «rabbi-yishmael-b-elisha» whole (cut+1)) ↔ whole = 0 ∧ 2 ≤ cut) := by
  refine ⟨by decide, ?_⟩
  simp [supply, show «rabbi-yishmael-b-elisha» ≠ «rabbi-tarfon» by decide]
  omega

end Talmud.MyrtleSupply
