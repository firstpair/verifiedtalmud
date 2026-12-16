import VerifiedTalmud.Catalog
/-! 8a:8. The coordinated phrases share a single concluding quorum word, leaving the proposed gloss grammatically available. Each expression now receives its own quorum. This is the textual basis for distinguishing two procedures even though both require three. -/
namespace Talmud.TheRepeatedQuorumForZimmun
open Catalog

def words : List String := ["תנא", "זימון", "בשלשה", "מאי", "זימון", "אילימא", "ברכת", "זימון", "והתניא", "זימון", "וברכת", "זימון", "בשלשה", "וכי", "תימא", "פרושי", "קמפרש", "מאי", "זימון", "ברכת", "זימון", "והתניא", "זימון", "בשלשה", "ברכת", "זימון", "בשלשה"]

abbrev joined218 := (words.drop 9).take 4
abbrev separate218 := words.drop 22

theorem textualCase  :
    ((words.drop 9).take 4 = ["זימון", "וברכת", "זימון", "בשלשה"]) ∧
    (joined218 = ["זימון","וברכת","זימון","בשלשה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 5 = ["זימון", "בשלשה", "ברכת", "זימון", "בשלשה"]) ∧
    (separate218 = ["זימון","בשלשה","ברכת","זימון","בשלשה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheRepeatedQuorumForZimmun
