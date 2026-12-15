import VerifiedTalmud.Catalog
/-! 20a:4–5. The challenge to Rabbi Shimon invokes the maternal sister. The reply treats this prohibition as admitting no exception. For this comparison take the earlier levirate permission as potentially removing the brother’s-wife prohibition before the later birth. -/
namespace Talmud.TheSisterObjectionToPriorPermission
open Catalog

def paragraph4 : List String := ["ולר'", "שמעון", "דאמר", "הואיל", "ובא", "ומצאה", "בהיתר", "ולא", "עמדה", "עליו", "שעה", "אחת", "באיסור", "אלא", "מעתה", "אחותו", "מאמו", "שנשאה", "אחיו", "מאביו", "ואחר", "כך", "נולד", "אח", "ומת", "תתייבם", "הואיל", "ובא", "ומצאה", "בהיתר"]
def paragraph5 : List String := ["איסור", "אחותו", "להיכן", "אזל", "הכא", "נמי", "איסור", "אחיו", "שלא", "היה", "בעולם", "להיכן", "אזל", "האי", "איסורא", "דלית", "ליה", "היתירא", "האי", "איסורא", "דאית", "ליה", "היתירא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev removed (priorPermission allowsException : Bool) := priorPermission && allowsException

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 2 = ["ולר'", "שמעון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 4 = ["הואיל", "ובא", "ומצאה", "בהיתר"] ∧
     (words.drop 15).take 5 = ["אחותו", "מאמו", "שנשאה", "אחיו", "מאביו"]) ∧
    (removed p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 43).take 10 = ["האי", "איסורא", "דלית", "ליה", "היתירא", "האי", "איסורא", "דאית", "ליה", "היתירא:"]) ∧
    (removed p true ≠ removed p false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheSisterObjectionToPriorPermission
