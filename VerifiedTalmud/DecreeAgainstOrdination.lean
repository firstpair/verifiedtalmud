import VerifiedTalmud.Catalog
/-! 14a:1. Four: the one who ordains is killed, the one ordained is killed, the city where ordination takes place is destroyed, and its boundaries are uprooted. Two: the city where ordination takes place is destroyed, and the boundaries where it takes place are uprooted. -/
namespace Talmud.DecreeAgainstOrdination
open Catalog

def words : List String := ["בטלו", "דיני", "קנסות", "מישראל", "שפעם", "אחת", "גזרה", "מלכות", "הרשעה", "גזירה", "על", "ישראל", "שכל", "הסומך", "יהרג", "וכל", "הנסמך", "יהרג", "ועיר", "שסומכין", "בה", "תיחרב", "ותחומין", "שסומכין", "בהן", "יעקרו"]

abbrev penalties (ordainer ordained city boundaries : Bool) : Nat := (if ordainer then 1 else 0) + (if ordained then 1 else 0) + (if city then 1 else 0) + (if boundaries then 1 else 0)

theorem textualCase (n : Nat) :
    ((words.drop 12).take 6 = ["שכל", "הסומך", "יהרג", "וכל", "הנסמך", "יהרג"]) ∧
    (n = penalties true true true true → n = 4) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

theorem consequence (n : Nat) :
    ((words.drop 18).take 8 = ["ועיר", "שסומכין", "בה", "תיחרב", "ותחומין", "שסומכין", "בהן", "יעקרו"]) ∧
    (n = penalties false false true true → n = 2) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

end Talmud.DecreeAgainstOrdination
