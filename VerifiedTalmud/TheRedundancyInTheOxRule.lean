import VerifiedTalmud.Catalog
/-! 37a:23. Hold forewarning for the first species fixed. Rav Zevid requires contrary evidence for exemption from full damages in the second. Rav Pappa treats the absence of forewarning there as sufficient. Compute in half awards. Rav Pappa’s reading already fixes the second payment at one. Rav Zevid’s reading lets the conclusion explain when the two awards diverge. -/
namespace Talmud.TheRedundancyInTheOxRule
open Catalog

def words : List String := ["אלא", "אי", "אמרת", "אינו", "מועד", "קתני", "פסקה", "מאי", "תו", "את", "שמועד", "לו", "משלם", "נזק", "שלם", "ואת", "שאינו", "מועד", "לו", "משלם", "ח\"נ", "עד", "השתא", "לא", "אשמעינן", "דהתם", "משלם", "ח\"נ", "ומועד", "משלם", "נזק", "שלם"]
def context37ap21 : List String := ["אמר", "רב", "ינאי", "מרישא", "נמי", "דיקא", "דקתני", "את", "שמועד", "לו", "משלם", "נזק", "שלם", "ואת", "שאינו", "מועד", "לו", "[משלם]", "ח\"נ"]
def context37ap8 : List String := ["רב", "זביד", "אמר", "ואינו", "מועד", "תנן", "הא", "סתמא", "הוי", "מועד", "רב", "פפא", "אמר", "אינו", "מועד", "תנן", "דסתמא", "לא", "הוי", "מועד"]
def context37ap22 : List String := ["אי", "אמרת", "בשלמא", "ואינו", "מועד", "קתני", "פרושי", "קא", "מפרש", "לה"]


def full (zevid contraryEvidence : Bool) := zevid && !contraryEvidence
def halfUnits (warned : Bool) : Nat := if warned then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((context37ap21.drop 0).take 3 = ["אמר", "רב", "ינאי"]) else
  if p = «rav-zevid» then decide ((context37ap8.drop 0).take 6 = ["רב", "זביד", "אמר", "ואינו", "מועד", "תנן"]) else
  if p = «rav-pappa» then decide ((context37ap8.drop 10).take 6 = ["רב", "פפא", "אמר", "אינו", "מועד", "תנן"]) else
  false

theorem unqualified (contrary : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 7 = ["אלא", "אי", "אמרת", "אינו", "מועד", "קתני", "פסקה"]) ∧
    (full true contrary ≠ full false contrary ↔ contrary = false) := by
  refine ⟨by decide, ?_⟩
  cases contrary <;> decide

theorem argument (contrary : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (context37ap22.drop 6).take 4 = ["פרושי", "קא", "מפרש", "לה"] ∧
     (words.drop 7).take 14 = ["מאי", "תו", "את", "שמועד", "לו", "משלם", "נזק", "שלם", "ואת", "שאינו", "מועד", "לו", "משלם", "ח\"נ"]) ∧
    (halfUnits (full false contrary) = 1 ∧ (halfUnits (full true contrary) = halfUnits true ↔ contrary = false)) := by
  refine ⟨by decide, ?_⟩
  cases contrary <;> decide

end Talmud.TheRedundancyInTheOxRule
