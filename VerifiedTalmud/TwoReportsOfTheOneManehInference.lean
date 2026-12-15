import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 12a:1–5. Use dinars for the one-maneh amount. Ashi’s proposed alternative treats the prior marriage as a special circumstance. Both reports preserve this distinction. The initial wording of the objection varies, while Sherevya removes the intervening interval in both versions. -/
namespace Talmud.TwoReportsOfTheOneManehInference
open Catalog

def paragraph1 : List String := ["אמר", "רבה", "זאת", "אומרת", "כנסה", "בחזקת", "בתולה", "ונמצאת", "בעולה", "יש", "לה", "כתובה", "מנה", "רב", "אשי", "אמר", "בעלמא", "לעולם", "אימא", "לך", "לית", "לה", "כלל", "ושאני", "הכא", "שהרי", "כנסה", "ראשון"]
def paragraph2 : List String := ["וניחוש", "שמא", "תחתיו", "זינתה", "אמר", "רב", "שרביא", "כגון", "שקידש", "ובעל", "לאלתר"]
def paragraph3 : List String := ["ואיכא", "דמתני", "לה", "אמתניתין", "בתולה", "אלמנה", "גרושה", "חלוצה", "מן", "הנישואין", "כתובתן", "מנה", "ואין", "להן", "טענת", "בתולין", "בתולה", "מן", "הנישואין", "היכי", "משכחת", "לה", "כגון", "שנכנסה", "לחופה", "ולא", "נבעלה"]
def paragraph4 : List String := ["אמר", "רבה", "זאת", "אומרת", "כנסה", "בחזקת", "בתולה", "ונמצאת", "בעולה", "כתובתה", "מנה", "רב", "אשי", "אמר", "לעולם", "אימא", "לך", "בעלמא", "לית", "לה", "כלל", "ושאני", "הכא", "שהרי", "נכנסה", "לחופה"]
def paragraph5 : List String := ["וליחוש", "שמא", "תחתיו", "זינתה", "אמר", "רב", "שרביא", "כגון", "שקידש", "ובעל", "לאלתר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev teachers := [«rabbah-b-nachmani»,«rav-ashi»,«rav-sherevya»]
abbrev amount (general priorMarriage : Bool) : Nat := if general || priorMarriage then 100 else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rav-ashi» then decide ((words.drop 13).take 2 = ["רב", "אשי"]) else
  if p = «rav-sherevya» then decide ((words.drop 33).take 2 = ["רב", "שרביא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-sherevya» = true ∧
     (words.drop 0).take 4 = ["אמר", "רבה", "זאת", "אומרת"] ∧
     (words.drop 9).take 4 = ["יש", "לה", "כתובה", "מנה"] ∧
     (words.drop 13).take 3 = ["רב", "אשי", "אמר"] ∧
     (words.drop 23).take 5 = ["ושאני", "הכא", "שהרי", "כנסה", "ראשון"] ∧
     (words.drop 39).take 4 = ["ואיכא", "דמתני", "לה", "אמתניתין"] ∧
     (words.drop 87).take 5 = ["ושאני", "הכא", "שהרי", "נכנסה", "לחופה"]) ∧
    (teachers.Nodup ∧ (amount true p ≠ amount false p ↔ p = false)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-sherevya» = true ∧
     (words.drop 32).take 7 = ["אמר", "רב", "שרביא", "כגון", "שקידש", "ובעל", "לאלתר"] ∧
     (words.drop 96).take 7 = ["אמר", "רב", "שרביא", "כגון", "שקידש", "ובעל", "לאלתר"]) ∧
    (paragraph2.head? ≠ paragraph5.head? ∧ paragraph2.drop 1 = paragraph5.drop 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReportsOfTheOneManehInference
