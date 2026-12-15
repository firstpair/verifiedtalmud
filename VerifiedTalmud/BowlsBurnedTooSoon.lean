import VerifiedTalmud.Catalog
/-! 100a:5–7. The flags mark that the bread was arranged on Shabbat, that the bowls were, and that the frankincense was burned on the next Shabbat. Unless both were set out on Shabbat and burned on the next one, the bread is unfit. Leave them for the following Shabbat: many days on the Table do no harm. The model counts the days on the Table and takes a full week as the minimum, which the mishna’s cases imply. -/
namespace Talmud.BowlsBurnedTooSoon
open Catalog

def paragraph5 : List String := ["מתני׳", "סידר", "את", "הלחם", "בשבת", "ואת", "הבזיכין", "לאחר", "השבת", "והקטיר", "את", "הבזיכין", "בשבת", "פסול", "אין", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא"]
def paragraph6 : List String := ["סידר", "את", "הלחם", "ואת", "הבזיכין", "בשבת", "והקטיר", "את", "הבזיכין", "לאחר", "השבת", "פסולה", "ואין", "חייבין", "עליהן", "משום", "פיגול", "נותר", "וטמא"]
def paragraph7 : List String := ["סידר", "את", "הלחם", "ואת", "הבזיכין", "לאחר", "השבת", "והקטיר", "את", "הבזיכין", "בשבת", "פסולה", "כיצד", "יעשה", "יניחנה", "לשבת", "הבאה", "שאפילו", "היא", "על", "השולחן", "ימים", "רבים", "אין", "בכך", "כלום:"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev shewbreadFit (breadOnShabbat bowlsOnShabbat burnedOnShabbat : Bool) : Bool := breadOnShabbat && bowlsOnShabbat && burnedOnShabbat
abbrev fitLater (daysOnTable : Nat) : Bool := decide (7 ≤ daysOnTable)

theorem textualCase (b : Bool) :
    ((words.drop 1).take 13 = ["סידר", "את", "הלחם", "בשבת", "ואת", "הבזיכין", "לאחר", "השבת", "והקטיר", "את", "הבזיכין", "בשבת", "פסול"]) ∧
    (shewbreadFit true false b = false ∧ shewbreadFit true true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 57).take 9 = ["שאפילו", "היא", "על", "השולחן", "ימים", "רבים", "אין", "בכך", "כלום:"]) ∧
    (fitLater 7 = true ∧ fitLater 13 = true ∧ fitLater 6 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BowlsBurnedTooSoon
