import VerifiedTalmud.Catalog
/-! 116a:8–9. The first flag marks words all wives say in anger, such as “divorce me”; only the claim that he already divorced her shows a quarrel. A woman does not brazenly lie to her husband’s face; the second flag marks his presence. -/
namespace Talmud.WifeWhoSaidYouDivorcedMe
open Catalog

def paragraph8 : List String := ["קטטה", "בינו", "לבינה", "וכו':", "היכי", "דמי", "קטטה", "בינו", "לבינה", "אמר", "רב", "יהודה", "אמר", "שמואל", "באומרת", "לבעלה", "גרשיני", "כולהו", "נמי", "אמרו", "הכי", "אלא", "באומרת", "לבעלה", "גירשתני"]
def paragraph9 : List String := ["וליהמנה", "מדרב", "המנונא", "דאמר", "רב", "המנונא", "אשה", "שאמרה", "לבעלה", "גירשתני", "נאמנת", "חזקה", "אין", "אשה", "מעיזה", "פניה", "בפני", "בעלה"]

def words : List String := paragraph8 ++ paragraph9
abbrev showsQuarrel (commonInAnger claimedDivorced : Bool) := claimedDivorced && !commonInAnger
abbrev credible (claimsToHisFace husbandPresent : Bool) := claimsToHisFace && husbandPresent

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 9).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 12).take 2 = ["אמר", "שמואל"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 17).take 8 = ["כולהו", "נמי", "אמרו", "הכי", "אלא", "באומרת", "לבעלה", "גירשתני"]) ∧
    (showsQuarrel true c = false ∧ showsQuarrel false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 36).take 7 = ["חזקה", "אין", "אשה", "מעיזה", "פניה", "בפני", "בעלה"]) ∧
    (credible true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WifeWhoSaidYouDivorcedMe
