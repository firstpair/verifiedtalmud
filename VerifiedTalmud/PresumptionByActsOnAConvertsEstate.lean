import VerifiedTalmud.Catalog
/-! 57a:4–7. The number is the height of the partition in handbreadths. Merely keeping the animal there does not establish presumption; a partition ten handbreadths high does. Acts: 0 making a partition, 1 plowing, 2 eating the fruit. Ulla says an act acquires a neighbor’s property exactly when it acquires a convert’s estate. Rav Sheshet answers that plowing acquires a convert’s estate but not a neighbor’s, and eating the fruit acquires a neighbor’s but not a convert’s. -/
namespace Talmud.PresumptionByActsOnAConvertsEstate
open Catalog

def paragraph4 : List String := ["מתני׳", "אלו", "דברים", "שיש", "להן", "חזקה", "ואלו", "דברים", "שאין", "להן", "חזקה", "היה", "מעמיד", "בהמה", "בחצר", "תנור", "ריחים", "וכיריים", "ומגדל", "תרנגולים", "ונותן", "זבלו", "בחצר", "אינה", "חזקה", "אבל", "עשה", "מחיצה", "לבהמתו", "גבוה", "עשרה", "טפחים", "וכן", "לתנור", "וכן", "לכיריים", "וכן", "לריחים", "הכניס", "תרנגולין", "לתוך", "הבית", "ועשה", "מקום", "לזבלו", "עמוק", "שלשה", "או", "גבוה", "שלשה", "הרי", "זו", "חזקה:"]
def paragraph5 : List String := ["גמ׳", "מאי", "שנא", "רישא", "ומאי", "שנא", "סיפא"]
def paragraph6 : List String := ["אמר", "עולא", "כל", "שאילו", "בנכסי", "הגר", "קנה", "בנכסי", "חבירו", "קנה", "כל", "שאילו", "בנכסי", "הגר", "לא", "קנה", "בנכסי", "חבירו", "לא", "קנה"]
def paragraph7 : List String := ["מתקיף", "לה", "רב", "ששת", "וכללא", "הוא", "והרי", "ניר", "דבנכסי", "הגר", "קנה", "בנכסי", "חבירו", "לא", "קנה", "והרי", "אכילת", "פירות", "דבנכסי", "חבירו", "קנה", "בנכסי", "הגר", "לא", "קנה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
abbrev establishes (partition : Nat) : Bool := decide (10 ≤ partition)
abbrev convertAcq (act : Nat) : Bool := act != 2
abbrev friendAcq (act : Nat) : Bool := act != 1
abbrev ullaRule (act : Nat) : Bool := convertAcq act == friendAcq act

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 61).take 1 = ["עולא"]) else
  if p = «rav-sheshet» then decide ((words.drop 82).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 25).take 7 = ["אבל", "עשה", "מחיצה", "לבהמתו", "גבוה", "עשרה", "טפחים"]) ∧
    (establishes 10 = true ∧ establishes 9 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 80).take 8 = ["מתקיף", "לה", "רב", "ששת", "וכללא", "הוא", "והרי", "ניר"]) ∧
    (ullaRule 0 = true ∧ convertAcq 1 = true ∧ friendAcq 1 = false ∧ convertAcq 2 = false ∧ friendAcq 2 = true ∧ ullaRule 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PresumptionByActsOnAConvertsEstate
