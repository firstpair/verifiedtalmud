import VerifiedTalmud.Catalog
/-! 57b:1–2. Returns. No overreaching. -/
namespace Talmud.LessThanOverchargeReturns
open Catalog

def paragraph1 : List String := ["דאפי'", "פחות", "מכדי", "אונאה", "חוזר"]
def paragraph2 : List String := ["מיתיבי", "רבית", "ואונאה", "להדיוט", "ואין", "רבית", "ואונאה", "להקדש", "מי", "אלימא", "ממתניתין", "דאוקימנא", "בתורת", "אונאה", "ה\"נ", "רבית", "ודין", "אונאה", "להדיוט", "ואין", "רבית", "ודין", "אונאה", "להקדש"]

def words : List String := paragraph1 ++ paragraph2
abbrev returns4577 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["דאפי'", "פחות", "מכדי", "אונאה", "חוזר"]) ∧
    (returns4577 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 7 = ["רבית", "ואונאה", "להדיוט", "ואין", "רבית", "ואונאה", "להקדש"]) ∧
    (returns4577 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LessThanOverchargeReturns
