import VerifiedTalmud.Catalog
/-! 26a:12–14. The flags mark the two verses and whether the original owner pays. Where the priest sold the field and the owner pays nothing, only “to the one from whom it was bought” keeps it from returning. Where the priest consecrated the field and the original owner redeems it with payment, only “It shall not be redeemed” keeps it from him. -/
namespace Talmud.BothVersesOnTheConsecratedFieldAreNeeded
open Catalog

def paragraph12 : List String := ["ואיצטריך", "לא", "יגאל", "ואיצטריכא", "למיכתב", "לאשר", "קנהו"]
def paragraph13 : List String := ["דאי", "כתב", "רחמנא", "לא", "יגאל", "דלא", "קא", "הדרה", "כלל", "אבל", "הכא", "דקא", "הדרה", "תיהדר", "למרה", "קמא", "כתב", "רחמנא", "לאשר", "קנהו"]
def paragraph14 : List String := ["ואי", "כתב", "רחמנא", "לאשר", "קנהו", "דלא", "קא", "יהבי", "בעלים", "דמי", "אבל", "הכא", "דקא", "יהבי", "דמי", "תיקום", "בידייהו", "כתב", "רחמנא", "לא", "יגאל"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev covered (loYigael asherKanahu ownerPays : Bool) : Bool := if ownerPays then loYigael else asherKanahu

theorem textualCase (l : Bool) :
    ((words.drop 16).take 7 = ["אבל", "הכא", "דקא", "הדרה", "תיהדר", "למרה", "קמא"]) ∧
    (covered l false false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a : Bool) :
    ((words.drop 37).take 7 = ["אבל", "הכא", "דקא", "יהבי", "דמי", "תיקום", "בידייהו"]) ∧
    (covered false a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BothVersesOnTheConsecratedFieldAreNeeded
