import VerifiedTalmud.Catalog
import VerifiedTalmud.DedicationWeek
/-! 8b:12. Read the sentence through 9a:1. If each celebration lasts seven days, a marriage on the eve still overlaps six days of the Festival. The replies on 9a:2–3 distinguish the principal day from the continued celebration. Assume a Festival of positive length starting the following day. -/
namespace Talmud.TheObjectionFromTheFestivalEve
open Catalog

def words : List String := ["מיתיבי", "כל", "אלו", "שאמרו", "אסורין", "לישא", "במועד"]

abbrev during1687 := Talmud.DedicationWeek.during

theorem textualCase (d t : Nat) :
    ((words.drop 0).take 7 = ["מיתיבי", "כל", "אלו", "שאמרו", "אסורין", "לישא", "במועד"]) ∧
    (during1687 d 7 t ∧ during1687 (d+1) 7 t ↔ during1687 (d+1) 6 t) := by
  refine ⟨by decide, ?_⟩
  exact (Talmud.DedicationWeek.eve d).1 t

theorem consequence (n d : Nat) :
    ((words.drop 4).take 3 = ["אסורין", "לישא", "במועד"]) ∧
    (0 < n → ¬during1687 (d+1) n d ∧ during1687 (d+1) n (d+1) ∧ during1687 d 7 (d+1)) := by
  refine ⟨by decide, ?_⟩
  unfold during1687 Talmud.DedicationWeek.during
  omega

end Talmud.TheObjectionFromTheFestivalEve
