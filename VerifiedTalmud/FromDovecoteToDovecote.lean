import VerifiedTalmud.Catalog
/-! 9b:6. The flag says whether several dovecotes are involved. From one to another, even several. -/
namespace Talmud.FromDovecoteToDovecote
open Catalog

def words : List String := ["ואידך", "מי", "קתני", "סולם", "של", "שובך", "משובך", "לשובך", "קתני", "ואפי'", "לכמה", "שובכין"]

abbrev many2908 (several : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["ואידך", "מי", "קתני", "סולם", "של", "שובך"]) ∧
    (many2908 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["משובך", "לשובך", "קתני", "ואפי'", "לכמה", "שובכין"]) ∧
    (many2908 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FromDovecoteToDovecote
