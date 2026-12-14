import VerifiedTalmud.Catalog
/-! 79b:10. A true flag marks produce still attached when she leaves the marriage. The question was that the two views seem identical. Rava locates the difference in one case. -/
namespace Talmud.AttachedAtDeparture
open Catalog

def words : List String := ["ר\"ש", "אומר", "מקום", "שיפה", "כחו:", "ר\"ש", "היינו", "ת\"ק", "אמר", "רבא", "מחוברין", "בשעת", "יציאה", "איכא", "בינייהו:"]

abbrev differ (attachedAtExit : Bool) := attachedAtExit

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["מחוברין", "בשעת", "יציאה", "איכא", "בינייהו:"]) ∧
    (differ a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 3 = ["מקום", "שיפה", "כחו:"]) ∧
    (differ a = differ b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AttachedAtDeparture
