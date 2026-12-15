import VerifiedTalmud.Catalog
/-! 24b:19. Abba Shaul reports his experience as a gravedigger. The order of names tracks narrator and subject. The plural report follows the return and supplies the name Absalom. -/
namespace Talmud.AbbaShaulAndTheLaterIdentification
open Catalog

def words : List String := ["תניא", "אבא", "שאול", "אומר", "קובר", "מתים", "הייתי", "פעם", "אחת", "נפתחה", "מערה", "תחתי", "ועמדתי", "בגלגל", "עינו", "של", "מת", "עד", "חוטמי", "כשחזרתי", "לאחורי", "אמרו", "עין", "של", "אבשלום", "היתה"]

abbrev story61 := («abba-shaul»,«absalom»)
abbrev order61 (x y : String) := words.idxOf x < words.idxOf y

def inPassage (p : Person) : Bool :=
  if p = «abba-shaul» then decide ((words.drop 1).take 2 = ["אבא", "שאול"]) else
  if p = «absalom» then decide ((words.drop 24).take 1 = ["אבשלום"]) else
  false

theorem textualCase  :
    (inPassage «abba-shaul» = true ∧
     inPassage «absalom» = true ∧
     (words.drop 0).take 7 = ["תניא", "אבא", "שאול", "אומר", "קובר", "מתים", "הייתי"] ∧
     (words.drop 12).take 5 = ["ועמדתי", "בגלגל", "עינו", "של", "מת"]) ∧
    (story61.1 ≠ story61.2 ∧ order61 "שאול" "אבשלום") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abba-shaul» = true ∧
     inPassage «absalom» = true ∧
     (words.drop 19).take 7 = ["כשחזרתי", "לאחורי", "אמרו", "עין", "של", "אבשלום", "היתה"]) ∧
    (order61 "כשחזרתי" "אמרו" ∧ order61 "אמרו" "אבשלום" ∧ words.idxOf "אבשלום" < words.length) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbaShaulAndTheLaterIdentification
