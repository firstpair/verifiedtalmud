import VerifiedTalmud.Catalog
/-! 98a:13. After three hundred dinars as in the aligned account, the price fits the balance but the value conveyed exceeds it. Count earlier sales separately. Every hundred-dinar parcel beginning at or below two hundred used was within the authority remaining then. -/
namespace Talmud.TheLastParcelOfAFourHundredDinarSettlement
open Catalog

def words : List String := ["היתה", "כתובתה", "ארבע", "מאות", "זוז", "ומכרה", "לזה", "במנה", "ולזה", "במנה", "ולאחרון", "יפה", "מנה", "ודינר", "במנה", "של", "אחרון", "בטל", "ושל", "כולן", "מכרן", "קיים:"]

abbrev within119 (used value : Nat) := used + value ≤ 400

theorem textualCase  :
    ((words.drop 0).take 5 = ["היתה", "כתובתה", "ארבע", "מאות", "זוז"] ∧
     (words.drop 10).take 5 = ["ולאחרון", "יפה", "מנה", "ודינר", "במנה"]) ∧
    (within119 300 100 ∧ ¬ within119 300 101) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (u : Nat) :
    ((words.drop 15).take 7 = ["של", "אחרון", "בטל", "ושל", "כולן", "מכרן", "קיים:"]) ∧
    (u ≤ 200 → within119 u 100) := by
  refine ⟨by decide, ?_⟩
  unfold within119
  omega

end Talmud.TheLastParcelOfAFourHundredDinarSettlement
