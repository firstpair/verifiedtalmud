import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 83a:1, 83a:6. In the exchange with Rav Sheshet, Rav Aḥa bar Huna cites preparatory tasks. Compare them with a completed service for the four specified grounds of liability. Assume no other disqualification. Encode no liability, warning and death as 0, 1 and 2. The positive inference allows two assignments, while the later explicit list selects the stronger one for the two services in question. -/
namespace Talmud.PreparationAndACompletedService
open Catalog

def paragraph1 : List String := ["לא", "משום", "זרות", "ולא", "משום", "טומאה", "ולא", "משום", "מחוסר", "בגדים", "ולא", "משום", "רחוץ", "ידים", "ורגלים"]
def paragraph6 : List String := ["גופא", "ואלו", "שבמיתה", "האוכל", "את", "הטבל", "וכהן", "טמא", "שאכל", "תרומה", "טהורה", "וזר", "שאכל", "את", "התרומה", "וזר", "ששימש", "וטמא", "ששימש", "וטבול", "יום", "ששימש", "ומחוסר", "בגדים", "ומחוסר", "כפרה", "ושלא", "רחץ", "ידים", "ורגלים", "ושתויי", "יין", "ופרועי", "ראש"]
def context82bp18 : List String := ["איתיביה", "היוצק", "והבולל", "והפותת", "המולח", "המניף", "המגיש", "והמסדר", "את", "השולחן", "המטיב", "את", "הנרות", "והקומץ", "והמקבל", "דמים", "בחוץ", "פטור"]
def context82bp19 : List String := ["ואין", "חייבין", "עליהן"]
def context82bp12 : List String := ["כהן", "ששימש", "בטומאה:", "בעא", "מיניה", "רב", "אחא", "בר", "הונא", "מרב", "ששת", "כהן", "ששימש", "בטומאה", "חייב", "מיתה", "בידי", "שמים", "או", "אין", "חייב", "מיתה", "בידי", "שמים"]
def context83ap2 : List String := ["הא", "מקטר", "חייב", "מאי", "לאו", "מיתה", "לא", "באזהרה"]
def context83ap3 : List String := ["אלא", "זר", "נמי", "לאזהרה", "והכתיב", "(במדבר", "יח,", "ז)", "והזר", "הקרב", "יומת", "הא", "כדאיתא", "והא", "כדאיתא"]
def words : List String := paragraph1 ++ paragraph6

def qualifies (finalAct lay impure garb washing : Bool) :=
  finalAct && (lay || impure || !garb || !washing)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-bar-huna-temple-service» then decide ((context82bp12.drop 5).take 4 = ["רב", "אחא", "בר", "הונא"]) else
  if p = «rav-sheshet» then decide ((context82bp12.drop 9).take 2 = ["מרב", "ששת"]) else
  false

theorem fourGrounds (l i g w : Bool) :
    (inPassage «rav-aha-bar-huna-temple-service» = true ∧
     inPassage «rav-sheshet» = true ∧
     (context82bp18.drop 1).take 3 = ["היוצק", "והבולל", "והפותת"] ∧
     (context82bp19.drop 0).take 3 = ["ואין", "חייבין", "עליהן"] ∧
     (words.drop 0).take 6 = ["לא", "משום", "זרות", "ולא", "משום", "טומאה"] ∧
     (words.drop 6).take 9 = ["ולא", "משום", "מחוסר", "בגדים", "ולא", "משום", "רחוץ", "ידים", "ורגלים"]) ∧
    (qualifies false l i g w = false ∧ (qualifies true l i g w = false ↔ l = false ∧ i = false ∧ g = true ∧ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> cases g <;> cases w <;> decide

theorem degreeOfLiability (b : Bool) :
    ((context83ap2.drop 0).take 8 = ["הא", "מקטר", "חייב", "מאי", "לאו", "מיתה", "לא", "באזהרה"] ∧
     (context83ap3.drop 11).take 4 = ["הא", "כדאיתא", "והא", "כדאיתא"] ∧
     (words.drop 16).take 2 = ["ואלו", "שבמיתה"] ∧
     (words.drop 30).take 4 = ["וזר", "ששימש", "וטמא", "ששימש"] ∧
     (words.drop 41).take 4 = ["ושלא", "רחץ", "ידים", "ורגלים"]) ∧
    (((if b then 2 else 1 : Nat) > 0) ∧ ((if b then 2 else 1 : Nat) = 2 ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PreparationAndACompletedService
