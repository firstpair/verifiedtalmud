import VerifiedTalmud.Catalog
/-! 39b:2–4. The sinner by his own law, the wicked of his family severely, the wicked of the world lightly. Levels: 0 light, 1 severe, 2 like the sinner. The wicked of his family receive his punishment, those of the world the severe one. -/
namespace Talmud.WickedOfHisFamilyAndOfTheWorld
open Catalog

def paragraph2 : List String := ["מאי", "איכא", "בין", "רשעים", "דמשפחתו", "לרשעים", "דעלמא", "בין", "צדיקים", "דמשפחתו", "לצדיקים", "דעלמא"]
def paragraph3 : List String := ["הוא", "בשאר", "עבירות", "בדיניה", "ורשעים", "דמשפחה", "בדין", "חמור", "ורשעים", "דעלמא", "בדין", "הקל", "צדיקי", "דהכא", "והכא", "פטירי"]
def paragraph4 : List String := ["גבי", "שבועה", "הוא", "ורשעים", "דמשפחה", "כדיניה", "ורשעים", "דעלמא", "בדין", "חמור", "וצדיקי", "דהכא", "והכא", "בדין", "הקל:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev severity (oath family : Bool) : Nat := if oath then (if family then 2 else 1) else (if family then 1 else 0)

theorem textualCase  :
    ((words.drop 16).take 8 = ["ורשעים", "דמשפחה", "בדין", "חמור", "ורשעים", "דעלמא", "בדין", "הקל"]) ∧
    (severity false true = 1 ∧ severity false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 31).take 7 = ["ורשעים", "דמשפחה", "כדיניה", "ורשעים", "דעלמא", "בדין", "חמור"]) ∧
    (severity true true = 2 ∧ severity true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WickedOfHisFamilyAndOfTheWorld
