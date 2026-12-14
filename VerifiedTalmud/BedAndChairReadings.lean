import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 29b:10–11. True records reading the bed in light of the chair, false the reverse. Ulla and Rabbi Yirmeya Rabba each explain the baraita by his own approach. The flag marks an intention to benefit from wearing the garment. -/
namespace Talmud.BedAndChairReadings
open Catalog

def paragraph10 : List String := ["עולא", "מתרץ", "לטעמיה", "ור'", "ירמיה", "רבה", "מתרץ", "לטעמיה", "עולא", "מתרץ", "לטעמיה", "מטה", "דומיא", "דכסא", "ור'", "ירמיה", "רבה", "מתרץ", "לטעמי'", "כסא", "דומיא", "דמטה"]
def paragraph11 : List String := ["מתיב", "רבה", "מוכרי", "כסות", "מוכרין", "כדרכן", "ובלבד", "שלא", "יתכוין", "בחמה", "מפני", "החמה", "ובגשמים", "מפני", "הגשמים", "והצנועין", "מפשילין", "במקל", "לאחוריהן", "והא", "הכא", "דאפשר", "למיעבד", "כצנועין", "דכי", "קטנים", "דמי", "וכי", "לא", "מתכוין", "שרי", "ר\"ש", "לכתחלה", "תיובתא", "דר\"י", "רבה", "תיובתא:"]

def words : List String := paragraph10 ++ paragraph11
abbrev reading (p : Person) : Option Bool := if p = «ulla» then some true else if p = «rabbi-yirmeyah-rabba» then some false else none
abbrev permitted (intends : Bool) := !intends

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 0).take 2 = ["עולא", "מתרץ"]) else
  if p = «rabbi-yirmeyah-rabba» then decide ((words.drop 4).take 2 = ["ירמיה", "רבה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 22).take 2 = ["מתיב", "רבה"]) else
  false

theorem textualCase  :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yirmeyah-rabba» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 11).take 3 = ["מטה", "דומיא", "דכסא"] ∧
     (words.drop 19).take 3 = ["כסא", "דומיא", "דמטה"]) ∧
    (reading «ulla» = some true ∧ reading «rabbi-yirmeyah-rabba» = some false ∧ reading «rabbah-b-nachmani» = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yirmeyah-rabba» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 26).take 5 = ["מוכרין", "כדרכן", "ובלבד", "שלא", "יתכוין"]) ∧
    (permitted i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.BedAndChairReadings
