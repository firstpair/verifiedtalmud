import VerifiedTalmud.Catalog
/-! 67b:6, 67b:7. Among the three classes, adding the contents changes the treatment of loose implements alone. Keep reservoirs and stores of wood separate. The baraita includes the internal storerooms by default. The final clause on 68a extends the grant to the service installations including the seasonal water supply and the wood store. -/
namespace Talmud.ThreeDescriptionsOfABathhouse
open Catalog

def paragraph6 : List String := ["מתני׳", "המוכר", "את", "המרחץ", "לא", "מכר", "את", "הנסרין", "ואת", "הספלין", "ואת", "הבלניות", "בזמן", "שאמר", "לו", "היא", "וכל", "מה", "שבתוכה", "הרי", "כולן", "מכורין", "בין", "כך", "ובין", "כך", "לא", "מכר", "לא", "את", "המגורות", "של", "מים", "ולא", "את", "אוצרות", "של", "עצים:"]
def paragraph7 : List String := ["גמ׳", "תנו", "רבנן", "המוכר", "את", "המרחץ", "מכר", "את", "בית", "הנסרין", "ואת", "בית", "היקמין", "ואת", "בית", "הספלים", "ואת", "בית", "הוילאות", "אבל", "לא", "את", "נסרין", "עצמן", "ולא", "יקמין", "עצמן", "ולא", "ספלים", "עצמן", "ולא", "וילאות", "עצמן", "ובזמן", "שאמר", "לו", "היא", "וכל", "מה", "שבתוכה", "הרי", "כולן", "מכורין", "בין", "כך", "ובין", "כך", "לא", "מכר", "לו", "את", "הבריכות", "המספקות", "לו", "מים", "בין"]
def context68ap1 : List String := ["בימות", "החמה", "ובימות", "הגשמים", "ולא", "בית", "כינוס", "העצים", "ואם", "אמר", "לו", "בית", "המרחץ", "וכל", "תשמישיו", "אני", "מוכר", "לך", "כולן", "מכורין"]
def words : List String := paragraph6 ++ paragraph7

inductive Terms where
  | bare | contents | allUses
  deriving DecidableEq
inductive Thing where
  | storageRoom | implements | supply
  deriving DecidableEq
def sold (t : Terms) : Thing → Bool
  | .storageRoom => true
  | .implements => decide (t ≠ .bare)
  | .supply => decide (t = .allUses)

theorem contents (x : Thing) :
    ((words.drop 4).take 8 = ["לא", "מכר", "את", "הנסרין", "ואת", "הספלין", "ואת", "הבלניות"] ∧
     (words.drop 22).take 16 = ["בין", "כך", "ובין", "כך", "לא", "מכר", "לא", "את", "המגורות", "של", "מים", "ולא", "את", "אוצרות", "של", "עצים:"]) ∧
    ((sold .bare x ≠ sold .contents x ↔ x = .implements)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem auxiliaries (t : Terms) :
    ((context68ap1.drop 0).take 8 = ["בימות", "החמה", "ובימות", "הגשמים", "ולא", "בית", "כינוס", "העצים"] ∧
     (context68ap1.drop 11).take 9 = ["בית", "המרחץ", "וכל", "תשמישיו", "אני", "מוכר", "לך", "כולן", "מכורין"] ∧
     (words.drop 44).take 4 = ["מכר", "את", "בית", "הנסרין"] ∧
     (words.drop 85).take 9 = ["לא", "מכר", "לו", "את", "הבריכות", "המספקות", "לו", "מים", "בין"]) ∧
    (sold t .storageRoom = true ∧ (sold t .supply = true ↔ t = .allUses)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ThreeDescriptionsOfABathhouse
