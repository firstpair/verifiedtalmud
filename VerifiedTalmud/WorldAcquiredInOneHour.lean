import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 10b:15–16. The flags mark one moment and many years. Rabbi wept: one acquires his world in one moment, another in many years. The flags mark the master still alive and his attendant’s death. Antoninus served Rabbi and Adrakan served Rav. This paragraph gives Rabbi’s words and introduces Rav’s reply, which continues on the next folio. -/
namespace Talmud.WorldAcquiredInOneHour
open Catalog

def paragraph15 : List String := ["יצתה", "בת", "קול", "ואמרה", "קטיעה", "בר", "שלום", "מזומן", "לחיי", "העוה\"ב", "בכה", "רבי", "ואמר", "יש", "קונה", "עולמו", "בשעה", "אחת", "ויש", "קונה", "עולמו", "בכמה", "שנים"]
def paragraph16 : List String := ["אנטונינוס", "שמשיה", "לרבי", "אדרכן", "שמשיה", "לרב", "כי", "שכיב", "אנטונינוס", "א\"ר", "נתפרדה", "חבילה", "כי", "שכיב", "אדרכן", "אמר", "רב"]

def words : List String := paragraph15 ++ paragraph16
abbrev acquiresWorld (oneMoment manyYears : Bool) := oneMoment || manyYears
abbrev bundleSeparated (masterAlive attendantDied : Bool) := masterAlive && attendantDied

def inPassage (p : Person) : Bool :=
  if p = «ketiya-b-shalom» then decide ((words.drop 4).take 3 = ["קטיעה", "בר", "שלום"]) else
  if p = «rabi» then decide ((words.drop 10).take 2 = ["בכה", "רבי"]) else
  if p = «antoninus1» then decide ((words.drop 23).take 2 = ["אנטונינוס", "שמשיה"]) else
  if p = «rav» then decide ((words.drop 38).take 2 = ["אמר", "רב"]) else
  if p = «adrakan» then decide ((paragraph16.drop 3).take 3 = ["אדרכן", "שמשיה", "לרב"]) else
  false

theorem textualCase  :
    (inPassage «ketiya-b-shalom» = true ∧
     inPassage «rabi» = true ∧
     inPassage «antoninus1» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 5 = ["יש", "קונה", "עולמו", "בשעה", "אחת"]) ∧
    (acquiresWorld true false = true ∧ acquiresWorld false true = true ∧ acquiresWorld false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «adrakan» = true ∧
     inPassage «ketiya-b-shalom» = true ∧
     inPassage «rabi» = true ∧
     inPassage «antoninus1» = true ∧
     inPassage «rav» = true ∧
     (words.drop 33).take 2 = ["נתפרדה", "חבילה"]) ∧
    (bundleSeparated true true = true ∧ bundleSeparated m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.WorldAcquiredInOneHour
