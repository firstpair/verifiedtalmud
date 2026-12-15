import VerifiedTalmud.Catalog
/-! 73b:7. The flags mark that the alley partnership was made and that the forgetful resident renounced his rights. The alley is permitted once partnership exists. The flags mark partnership and renunciation. Without partnership, the alley is forbidden unless renounced, which raises the Gemara’s question. -/
namespace Talmud.ForgottenResidentInTheAlley
open Catalog

def words : List String := ["אימא", "סיפא", "עירבו", "בחצירות", "ונשתתפו", "במבוי", "ושכח", "אחד", "מבני", "חצר", "ולא", "עירב", "מותרים", "כאן", "וכאן", "היכי", "דמי", "אי", "דלא", "בטיל", "אמאי", "מותרים", "אלא", "פשיטא", "דבטיל", "אימא", "סיפא", "שכח", "אחד", "מבני", "מבוי", "ולא", "נשתתפו", "מותרין", "בחצירות", "ואסורין", "במבוי", "ואי", "דבטיל", "אמאי", "אסורין", "במבוי"]

abbrev permittedAlley (shared renounced : Bool) : Bool := shared || renounced

theorem textualCase (r : Bool) :
    ((words.drop 6).take 8 = ["ושכח", "אחד", "מבני", "חצר", "ולא", "עירב", "מותרים", "כאן"]) ∧
    (permittedAlley true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 27).take 10 = ["שכח", "אחד", "מבני", "מבוי", "ולא", "נשתתפו", "מותרין", "בחצירות", "ואסורין", "במבוי"]) ∧
    (permittedAlley false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ForgottenResidentInTheAlley
