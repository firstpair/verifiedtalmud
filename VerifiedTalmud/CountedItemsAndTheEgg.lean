import VerifiedTalmud.Catalog
/-! 3b:15–17. The first flag selects Rabbi Shimon ben Lakish’s reading, that anything at times counted is meant; without it the reading is Rabbi Yoḥanan’s, that only what is always counted is meant. It follows the tanna of the litra of dried figs, for whom anything counted is not nullified, even in a rabbinic prohibition. -/
namespace Talmud.CountedItemsAndTheEgg
open Catalog

def paragraph15 : List String := ["הראוי", "לערלה", "ערלה", "הראוי", "לכלאי", "הכרם", "כלאי", "הכרם", "ואתמר", "עלה", "רבי", "יוחנן", "אמר", "את", "שדרכו", "למנות", "שנינו", "ורבי", "שמעון", "בן", "לקיש", "אמר", "כל", "שדרכו", "למנות", "שנינו"]
def paragraph16 : List String := ["הניחא", "לרבי", "שמעון", "בן", "לקיש", "אלא", "לרבי", "יוחנן", "מאי", "איכא", "למימר"]
def paragraph17 : List String := ["אמר", "רב", "פפא", "האי", "תנא", "תנא", "דליטרא", "קציעות", "הוא", "דאמר", "כל", "דבר", "שבמנין", "אפילו", "בדרבנן", "לא", "בטיל", "וכל", "שכן", "בדאורייתא"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev significant (anyCountedSuffices alwaysCounted sometimesCounted : Bool) := alwaysCounted || (anyCountedSuffices && sometimesCounted)
abbrev annulled (counted figsTanna : Bool) := !(counted && figsTanna)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 5 = ["רבי", "יוחנן", "אמר", "את", "שדרכו"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 7 = ["ורבי", "שמעון", "בן", "לקיש", "אמר", "כל", "שדרכו"]) else
  if p = «rav-pappa» then decide ((words.drop 37).take 5 = ["אמר", "רב", "פפא", "האי", "תנא"]) else
  false

theorem textualCase (v s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 13).take 4 = ["את", "שדרכו", "למנות", "שנינו"] ∧
     (words.drop 22).take 4 = ["כל", "שדרכו", "למנות", "שנינו"]) ∧
    (significant true false true = true ∧ significant false false true = false ∧ significant v true s = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 47).take 7 = ["כל", "דבר", "שבמנין", "אפילו", "בדרבנן", "לא", "בטיל"]) ∧
    (annulled true true = false ∧ annulled c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CountedItemsAndTheEgg
