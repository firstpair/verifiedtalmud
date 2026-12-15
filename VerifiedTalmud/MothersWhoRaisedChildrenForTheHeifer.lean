import VerifiedTalmud.Catalog
/-! 106a:13. Their wage came from the Temple chamber’s collection; Abba Shaul disagrees. The first flag marks Abba Shaul’s view, the second the wealthy women of Jerusalem. For him they supported the mothers. -/
namespace Talmud.MothersWhoRaisedChildrenForTheHeifer
open Catalog

def words : List String := ["ת\"ר", "נשים", "המגדלות", "בניהן", "לפרה", "היו", "נוטלות", "שכרן", "מתרומת", "הלשכה", "אבא", "שאול", "אומר", "נשים", "יקרות", "שבירושלים", "היו", "זנות", "אותן", "ומפרנסות", "אותן"]

abbrev chamberPays (abbaShaul : Bool) : Bool := !abbaShaul
abbrev womenPay (abbaShaul wealthyWomen : Bool) : Bool := abbaShaul && wealthyWomen

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 10).take 2 = ["אבא", "שאול"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     (words.drop 5).take 5 = ["היו", "נוטלות", "שכרן", "מתרומת", "הלשכה"]) ∧
    (chamberPays false = true ∧ chamberPays true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «abba-shaul» = true ∧
     (words.drop 13).take 6 = ["נשים", "יקרות", "שבירושלים", "היו", "זנות", "אותן"]) ∧
    (womenPay true true = true ∧ womenPay false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MothersWhoRaisedChildrenForTheHeifer
