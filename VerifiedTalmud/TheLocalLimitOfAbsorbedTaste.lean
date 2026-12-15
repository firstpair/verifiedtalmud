import VerifiedTalmud.Catalog
/-! 97a:13. Index locations on the touched wafer or piece by natural numbers. Assume at least one location did not absorb taste. Compare two patterns of absorption, considering this source of prohibition alone. -/
namespace Talmud.TheLocalLimitOfAbsorbedTaste
open Catalog

def words : List String := ["רקיק", "שנגע", "ברקיק", "וחתיכה", "בחתיכה", "לא", "כל", "הרקיקין", "ולא", "כל", "החתיכות", "אסורין", "אינו", "אסור", "אלא", "במקום", "שבלע:"]

abbrev forbidden (absorbs : Nat → Prop) (point : Nat) := absorbs point

theorem textualCase (absorbs : Nat → Prop) (dry : Nat) (h : ¬ absorbs dry) :
    ((words.drop 5).take 7 = ["לא", "כל", "הרקיקין", "ולא", "כל", "החתיכות", "אסורין"]) ∧
    (¬ (∀ i, forbidden absorbs i)) := by
  refine ⟨by decide, ?_⟩
  exact fun all => h (all dry)

theorem consequence (small large : Nat → Prop) (contained : ∀ i, small i → large i) :
    ((words.drop 12).take 5 = ["אינו", "אסור", "אלא", "במקום", "שבלע:"]) ∧
    (∀ i, forbidden small i → forbidden large i) := by
  refine ⟨by decide, ?_⟩
  exact contained

end Talmud.TheLocalLimitOfAbsorbedTaste
