import VerifiedTalmud.Catalog
/-! 114a:4–5. Beit Shammai bless the day first and then the wine; Beit Hillel bless the wine first. The number gives the position of the blessing of the day: first for Beit Shammai, second for Beit Hillel. Because the day causes the wine to be brought, and the day was sanctified before the wine came. The flags mark these two reasons; either suffices for their view. -/
namespace Talmud.KiddushOrderOfBlessings
open Catalog

def paragraph4 : List String := ["מתני׳", "מזגו", "לו", "כוס", "ראשון", "ב\"ש", "אומרים", "מברך", "על", "היום", "ואחר", "כך", "מברך", "על", "היין", "וב\"ה", "אומרים", "מברך", "על", "היין", "ואחר", "כך", "מברך", "על", "היום:"]
def paragraph5 : List String := ["גמ׳", "ת\"ר", "דברים", "שבין", "ב\"ש", "וב\"ה", "בסעודה", "ב\"ש", "אומרים", "מברך", "על", "היום", "ואח\"כ", "מברך", "על", "היין", "מפני", "שהיום", "גורם", "ליין", "שיבא", "וכבר", "קידש", "היום", "ועדיין", "יין", "לא", "בא"]

def words : List String := paragraph4 ++ paragraph5
abbrev dayBlessingPos (shammai : Bool) : Nat := if shammai then 1 else 2
abbrev dayFirst (dayCausesWine sanctifiedBeforeWine : Bool) : Bool := dayCausesWine || sanctifiedBeforeWine

theorem textualCase  :
    ((words.drop 17).take 6 = ["מברך", "על", "היין", "ואחר", "כך", "מברך"]) ∧
    (dayBlessingPos true = 1 ∧ dayBlessingPos false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 41).take 5 = ["מפני", "שהיום", "גורם", "ליין", "שיבא"]) ∧
    (dayFirst true s = true ∧ dayFirst false true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.KiddushOrderOfBlessings
