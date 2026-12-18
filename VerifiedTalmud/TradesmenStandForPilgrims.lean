import VerifiedTalmud.Catalog
/-! 54b:6. The flag says whether those arriving are first-fruit pilgrims. Our brothers, come in peace. -/
namespace Talmud.TradesmenStandForPilgrims
open Catalog

def words : List String := ["ולא", "והתנן", "כל", "בעלי", "אומניות", "עומדים", "מפניהם", "ושואלין", "בשלומן", "ואומרין", "להם", "אחינו", "אנשי", "מקום", "פלוני", "בואכם", "בשלום"]

abbrev stand2659 (pilgrims : Bool) : Bool := pilgrims

theorem textualCase  :
    ((words.drop 0).take 7 = ["ולא", "והתנן", "כל", "בעלי", "אומניות", "עומדים", "מפניהם"]) ∧
    (stand2659 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 8 = ["ואומרין", "להם", "אחינו", "אנשי", "מקום", "פלוני", "בואכם", "בשלום"]) ∧
    (stand2659 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TradesmenStandForPilgrims
