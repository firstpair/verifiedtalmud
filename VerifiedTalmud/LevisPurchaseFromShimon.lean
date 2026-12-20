import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92a:8, 92a:9, 92a:10. Index the illustrative roles in transfer order. Shimon is both the first buyer and the second seller. Preserve the initial creditor’s choice subject to the two qualifications that follow. Fix the absence of an equivalent plot still held by Shimon and vary quality. Allow an equivalent retained plot to block the creditor’s choice of Levi. Limit the comparison to the three grades in this exchange. -/
namespace Talmud.LevisPurchaseFromShimon
open Catalog

def paragraph8 : List String := ["אמר", "רבה", "ראובן", "שמכר", "כל", "שדותיו", "לשמעון", "וחזר", "שמעון", "ומכר", "שדה", "אחת", "ללוי", "ואתא", "בעל", "חוב", "דראובן", "רצה", "מזה", "גובה", "רצה", "מזה", "גובה"]
def paragraph9 : List String := ["ולא", "אמרן", "אלא", "דזבנה", "בינונית", "אבל", "זבנה", "עידית", "וזבורית", "מצי", "אמר", "ליה", "להכי", "טרחי", "וזביני", "ארעא", "דלא", "חזיא", "לך"]
def paragraph10 : List String := ["ובינונית", "נמי", "לא", "אמרן", "אלא", "דלא", "שבק", "בינונית", "דכוותה"]
def words : List String := paragraph8 ++ paragraph9 ++ paragraph10

inductive Grade where
  | high | middle | low
  deriving DecidableEq
def eligible (grade : Grade) (equivalentLeft : Bool) :=
  decide (grade = .middle) && !equivalentLeft
def sellers := [«reuven-ketubot-field-example»,«shimon-ketubot-field-example»,«levi-ketubot-field-example»]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["אמר", "רבה"]) else
  if p = «reuven-ketubot-field-example» then decide ((words.drop 2).take 1 = ["ראובן"]) else
  if p = «shimon-ketubot-field-example» then decide ((words.drop 6).take 1 = ["לשמעון"]) else
  if p = «levi-ketubot-field-example» then decide ((words.drop 12).take 1 = ["ללוי"]) else
  false

theorem intermediateBuyer :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «reuven-ketubot-field-example» = true ∧
     inPassage «shimon-ketubot-field-example» = true ∧
     inPassage «levi-ketubot-field-example» = true ∧
     (words.drop 0).take 13 = ["אמר", "רבה", "ראובן", "שמכר", "כל", "שדותיו", "לשמעון", "וחזר", "שמעון", "ומכר", "שדה", "אחת", "ללוי"] ∧
     (words.drop 17).take 6 = ["רצה", "מזה", "גובה", "רצה", "מזה", "גובה"]) ∧
    (sellers.Nodup ∧ sellers.take 2 = [«reuven-ketubot-field-example»,«shimon-ketubot-field-example»] ∧ sellers.drop 1 = [«shimon-ketubot-field-example»,«levi-ketubot-field-example»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem quality (g : Grade) :
    (inPassage «levi-ketubot-field-example» = true ∧
     (words.drop 23).take 9 = ["ולא", "אמרן", "אלא", "דזבנה", "בינונית", "אבל", "זבנה", "עידית", "וזבורית"]) ∧
    (eligible g false = true ↔ g = .middle) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem equivalentLand (g : Grade) :
    (inPassage «shimon-ketubot-field-example» = true ∧
     inPassage «levi-ketubot-field-example» = true ∧
     (words.drop 42).take 9 = ["ובינונית", "נמי", "לא", "אמרן", "אלא", "דלא", "שבק", "בינונית", "דכוותה"]) ∧
    (eligible g true ≠ eligible g false ↔ g = .middle) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.LevisPurchaseFromShimon
