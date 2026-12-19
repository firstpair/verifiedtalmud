import VerifiedTalmud.Catalog
/-! 18b:3. One writes. All of you. -/
namespace Talmud.SaidToAllOfYou
open Catalog

def words : List String := ["היכי", "דמי", "אילימא", "דלא", "אמר", "להו", "כולכם", "והא", "תנן", "אמר", "לעשרה", "כתבו", "גט", "לאשתי", "אחד", "כותב", "ושנים", "חותמין", "אלא", "דאמר", "להו", "כולכם"]

abbrev allOfYou5420 : Bool := true

theorem textualCase  :
    ((words.drop 14).take 4 = ["אחד", "כותב", "ושנים", "חותמין"]) ∧
    (allOfYou5420 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 18).take 4 = ["אלא", "דאמר", "להו", "כולכם"]) ∧
    (allOfYou5420 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaidToAllOfYou
