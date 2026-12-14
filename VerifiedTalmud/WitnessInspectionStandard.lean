import VerifiedTalmud.Catalog
/-! 7a:11–12. The second flag records a perforation at the place the sword struck. The strict question of Abaye and Rava asks for the explicit sight. Shmuel is satisfied by the appearance of adulterers. -/
namespace Talmud.WitnessInspectionStandard
open Catalog

def paragraph11 : List String := ["אמר", "רב", "אשי", "אם", "תמצא", "לומר", "שלם", "הוה", "דלמא", "במקום", "סייף", "נקב", "הוה"]
def paragraph12 : List String := ["בבועל", "את", "הערוה", "היכי", "הוו", "עבדי", "אביי", "ורבא", "דאמרי", "תרוייהו", "ראיתם", "כמכחול", "בשפופרת", "ורבנן", "היכי", "דיינו", "כשמואל", "דאמר", "שמואל", "במנאפים", "משיראו", "כמנאפים:"]

def words : List String := paragraph11 ++ paragraph12
abbrev viable (intact holeAtSword : Bool) := intact && !holeAtSword
abbrev shmuelTest (appear _explicit : Bool) := appear
abbrev strictTest (appear explicit : Bool) := appear && explicit

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 2).take 1 = ["אשי"]) else
  if p = «abaye» then decide ((words.drop 19).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["ורבא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 29).take 1 = ["כשמואל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 5 = ["דלמא", "במקום", "סייף", "נקב", "הוה"]) ∧
    (viable true h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a e : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 23).take 3 = ["ראיתם", "כמכחול", "בשפופרת"] ∧
     (words.drop 32).take 3 = ["במנאפים", "משיראו", "כמנאפים:"]) ∧
    (strictTest a e ≠ shmuelTest a e ↔ a = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases e <;> decide

end Talmud.WitnessInspectionStandard
