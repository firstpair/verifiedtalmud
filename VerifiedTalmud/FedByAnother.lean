import VerifiedTalmud.Catalog
/-! 33b:4. The flag says whether another fed him. Another fed him. -/
namespace Talmud.FedByAnother
open Catalog

def words : List String := ["והא", "נגיעה", "היא", "מדקתני", "נאכלין", "בידים", "מסואבות", "מי", "לא", "עסקינן", "דקא", "ספי", "ליה", "חבריה"]

abbrev contact2893 (fedByOther : Bool) : Bool := !fedByOther

theorem textualCase  :
    ((words.drop 0).take 3 = ["והא", "נגיעה", "היא"]) ∧
    (contact2893 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 7 = ["מי", "לא", "עסקינן", "דקא", "ספי", "ליה", "חבריה"]) ∧
    (contact2893 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FedByAnother
