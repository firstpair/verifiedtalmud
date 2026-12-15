import VerifiedTalmud.Catalog
/-! 39a:5–6. For other transgressions punishment may be suspended two or three generations; for a false oath it comes at once. The flags mark exposure to fire and water and exposure to a false oath. Wood and stones that fire and water do not consume are consumed by a false oath. -/
namespace Talmud.FalseOathConsumesStones
open Catalog

def paragraph5 : List String := ["וכל", "עבירות", "שבתורה", "אם", "יש", "לו", "זכות", "תולין", "לו", "שנים", "ושלשה", "דורות", "וכאן", "נפרעין", "ממנו", "לאלתר", "שנאמר", "(זכריה", "ה,", "ד)", "הוצאתיה", "נאם", "ה'", "צבאות", "ובאה", "אל", "בית", "הגנב", "ואל", "בית", "הנשבע", "בשמי", "לשקר", "ולנה", "בתוך", "ביתו", "וכלתו", "ואת", "עציו", "ואת", "אבניו"]
def paragraph6 : List String := ["הוצאתיה", "לאלתר", "ובאה", "אל", "בית", "הגנב", "זה", "הגונב", "דעת", "הבריות", "שאין", "לו", "ממון", "אצל", "חבירו", "וטוענו", "ומשביעו", "ואל", "בית", "הנשבע", "בשמי", "לשקר", "כמשמעו", "ולנה", "בתוך", "ביתו", "וכלתו", "ואת", "עציו", "ואת", "אבניו", "הא", "למדת", "דברים", "שאין", "אש", "ומים", "מכלין", "אותן", "שבועת", "שקר", "מכלה", "אותן"]

def words : List String := paragraph5 ++ paragraph6
abbrev suspendedFor (generations : Nat) : Prop := 2 ≤ generations ∧ generations ≤ 3
abbrev survives (byFireWater byFalseOath : Bool) : Bool := !byFalseOath

theorem textualCase (g : Nat) :
    ((words.drop 7).take 5 = ["תולין", "לו", "שנים", "ושלשה", "דורות"]) ∧
    (suspendedFor g ↔ (g = 2 ∨ g = 3)) := by
  refine ⟨by decide, ?_⟩
  unfold suspendedFor
  omega

theorem consequence (f : Bool) :
    ((words.drop 74).take 10 = ["דברים", "שאין", "אש", "ומים", "מכלין", "אותן", "שבועת", "שקר", "מכלה", "אותן"]) ∧
    (survives f true = false ∧ survives true false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FalseOathConsumesStones
