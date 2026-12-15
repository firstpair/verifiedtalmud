import VerifiedTalmud.Catalog
/-! 79b:13–14. The first flag marks Jerusalem, the second that the owner is a priest, the third the Land of Israel. Chickens may not be raised in Jerusalem because of sacrificial food, nor by priests in the Land of Israel because of their pure food. Traps for doves may be spread only thirty ris from settled land; d is the distance in ris of a permitted trap. -/
namespace Talmud.TrapsThirtyRisFromSettlement
open Catalog

def paragraph13 : List String := ["אין", "מגדלין", "תרנגולין", "בירושלים", "מפני", "הקדשים", "ולא", "כהנים", "בארץ", "ישראל", "מפני", "הטהרות"]
def paragraph14 : List String := ["אין", "מגדלין", "חזירין", "בכל", "מקום", "לא", "יגדל", "אדם", "את", "הכלב", "אלא", "אם", "כן", "היה", "קשור", "בשלשלת", "אין", "פורסין", "נישובים", "ליונים", "אלא", "אם", "כן", "היה", "רחוק", "מן", "הישוב", "ל'", "ריס:"]

def words : List String := paragraph13 ++ paragraph14
abbrev minRis : Nat := 30
abbrev mayRaiseChickens (jerusalem priest inLand : Bool) : Bool := !jerusalem && !(priest && inLand)

theorem textualCase (p l : Bool) :
    ((words.drop 0).take 6 = ["אין", "מגדלין", "תרנגולין", "בירושלים", "מפני", "הקדשים"]) ∧
    (mayRaiseChickens true p l = false ∧ mayRaiseChickens false true true = false ∧ mayRaiseChickens false false l = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

theorem consequence (d : Nat) :
    ((words.drop 28).take 11 = ["אין", "פורסין", "נישובים", "ליונים", "אלא", "אם", "כן", "היה", "רחוק", "מן", "הישוב"]) ∧
    (minRis ≤ d → 29 < d) := by
  refine ⟨by decide, ?_⟩
  unfold minRis
  omega

end Talmud.TrapsThirtyRisFromSettlement
