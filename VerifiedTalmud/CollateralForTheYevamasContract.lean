import VerifiedTalmud.Catalog
/-! 80b:11–13. Distinguish the first husband’s estate in levirate marriage from the husband’s own estate in ordinary marriage. Compare the general charge with the rejected restriction to a chosen asset. For divorce in either stated case assume the same contract amount, sufficient assets and no independent gift. The liability is one contract. A positive amount separates it from a doubled award. -/
namespace Talmud.CollateralForTheYevamasContract
open Catalog

def paragraph11 : List String := ["כנסה", "הרי", "היא", "כאשתו", "לכל", "דבר", "בלבד", "שתהא", "כתובתה", "על", "נכסי", "בעלה", "הראשון"]
def paragraph12 : List String := ["לא", "יאמר", "לה", "הרי", "כתובתיך", "מונחת", "על", "השלחן", "אלא", "כל", "נכסיו", "אחראין", "לכתובתה", "וכן", "לא", "יאמר", "אדם", "לאשתו", "הרי", "כתובתיך", "מונחת", "על", "השלחן", "אלא", "כל", "נכסיו", "אחראין", "לכתובתה"]
def paragraph13 : List String := ["גירשה", "אין", "לה", "אלא", "כתובה", "החזירה", "הרי", "היא", "ככל", "הנשים", "ואין", "לה", "אלא", "כתובה", "בלבד:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
def security (levirate firstEstate : Bool) := levirate == firstEstate
def covered (levirate firstEstate reserveOnly chosen : Bool) := security levirate firstEstate && (!reserveOnly || chosen)
def claim (contract estate : Nat) := min contract estate

theorem textualCase (y first chosen : Bool) :
    ((words.drop 0).take 13 = ["כנסה", "הרי", "היא", "כאשתו", "לכל", "דבר", "בלבד", "שתהא", "כתובתה", "על", "נכסי", "בעלה", "הראשון"] ∧
     (words.drop 13).take 13 = ["לא", "יאמר", "לה", "הרי", "כתובתיך", "מונחת", "על", "השלחן", "אלא", "כל", "נכסיו", "אחראין", "לכתובתה"] ∧
     (words.drop 26).take 5 = ["וכן", "לא", "יאמר", "אדם", "לאשתו"]) ∧
    (covered y first false chosen ≠ covered y first true chosen ↔ y = first ∧ chosen = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases first <;> cases chosen <;> decide

theorem consequence (n assets : Nat) :
    ((words.drop 41).take 15 = ["גירשה", "אין", "לה", "אלא", "כתובה", "החזירה", "הרי", "היא", "ככל", "הנשים", "ואין", "לה", "אלא", "כתובה", "בלבד:"]) ∧
    (n ≤ assets → claim n assets = n ∧ (claim n assets = n + n ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [claim]
  omega

end Talmud.CollateralForTheYevamasContract
