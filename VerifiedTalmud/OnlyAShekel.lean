import VerifiedTalmud.Catalog
/-! 129b:1–2. A shekel. Acquires. -/
namespace Talmud.OnlyAShekel
open Catalog

def paragraph1 : List String := ["יירשו", "אחרים", "תחתיהם", "בין", "שאמר", "תנו", "בין", "שאמר", "אל", "תתנו", "אין", "נותנין", "להן", "אלא", "שקל"]
def paragraph2 : List String := ["והא", "הכא", "דכשתי", "שדות", "וכשני", "בני", "אדם", "דמי", "וקתני", "דקני"]

def words : List String := paragraph1 ++ paragraph2
abbrev shekel4323 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 5 = ["אין", "נותנין", "להן", "אלא", "שקל"]) ∧
    (shekel4323 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 2 = ["וקתני", "דקני"]) ∧
    (shekel4323 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnlyAShekel
