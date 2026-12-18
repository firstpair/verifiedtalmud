import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PlasterSequence
open Catalog

/- SOURCE: Sotah 35b:8–9.
MODELING: Judah’s answer to Shimon distinguishes initial concealment from copying after the plaster came off. Order by successive events. -/

def account (p : Person) (writing : Nat) (cover : Nat) (removeTime : Nat) (copy : Nat) := p=«rabbi-yehudah-b-ilai» ∧ writing<cover ∧ cover<removeTime ∧ removeTime<copy

def attribution9 : List String := ["אמר", "לו", "רבי", "שמעון", "לדבריך", "היאך", "למדו", "אומות", "של", "אותו", "הזמן", "תורה", "אמר", "לו", "בינה", "יתירה", "נתן", "בהם", "הקב\"ה", "ושיגרו", "נוטירין", "שלהן", "וקילפו", "את", "הסיד", "והשיאוה", "ועל", "דבר", "זה", "נתחתם", "גזר", "דינם", "לבאר", "שחת", "שהיה", "להן", "ללמד", "ולא", "למדו"]

def participant (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((attribution9.drop 0).take 4 = ["אמר", "לו", "רבי", "שמעון"]) else
  false

theorem interveningActs (writing : Nat) (cover : Nat) (removeTime : Nat) (copy : Nat) : (participant «shimon-bar-yochai» = true) ∧
    (account «rabbi-yehudah-b-ilai» writing cover removeTime copy → writing+3≤copy) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

theorem earliestAccess (writing : Nat) (cover : Nat) (removeTime : Nat) (copy : Nat) : (participant «shimon-bar-yochai» = true) ∧
    (account «rabbi-yehudah-b-ilai» writing cover removeTime copy → copy=writing+3 → cover=writing+1 ∧ removeTime=writing+2) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

end Talmud.PlasterSequence
