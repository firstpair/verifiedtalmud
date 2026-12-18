import VerifiedTalmud.Catalog
/-! 24b:1. The flag says whether the Levite can sing in one voice. One sound. -/
namespace Talmud.LevitesSingAsOne
open Catalog

def words : List String := ["(דברי", "הימים", "ב", "ה,", "יג)", "ויהי", "כאחד", "למחצצרים", "ולמשוררים", "להשמיע", "קול", "אחד:"]

abbrev fit3078 (oneVoice : Bool) : Bool := oneVoice

theorem textualCase  :
    ((words.drop 5).take 4 = ["ויהי", "כאחד", "למחצצרים", "ולמשוררים"]) ∧
    (fit3078 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["להשמיע", "קול", "אחד:"]) ∧
    (fit3078 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevitesSingAsOne
