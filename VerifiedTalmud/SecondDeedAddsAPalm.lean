import VerifiedTalmud.Catalog
/-! 44a:3–4. Rav Pappa’s qualification is applied to the case under discussion. Rav Pappa says Rav Naḥman agrees that a deed adding a palm tree was written for the addition. -/
namespace Talmud.SecondDeedAddsAPalm
open Catalog

def paragraph3 : List String := ["לאו", "מי", "איתמר", "עלה", "אמר", "רב", "פפא", "ומודה", "ר\"נ", "דאי", "אוסיף", "ביה", "דיקלא", "לתוספת", "כתביה", "הכא", "נמי", "הא", "אוסיף", "לה", "מידי"]
def paragraph4 : List String := ["גופא", "אמר", "רב", "נחמן", "שני", "שטרות", "היוצאין", "בזה", "אחר", "זה", "ביטל", "שני", "את", "הראשון", "אמר", "רב", "פפא", "ומודה", "רב", "נחמן", "דאי", "אוסיף", "ביה", "דיקלא", "לתוספת", "כתביה", "פשיטא", "ראשון", "במכר", "ושני", "במתנה", "ליפות", "כחו", "הוא", "דכתב", "ליה", "משום", "דינא", "דבר", "מצרא"]

def words : List String := paragraph3 ++ paragraph4
abbrev cancels (addedSomething : Bool) := !addedSomething

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 23).take 2 = ["רב", "נחמן"]) else
  if p = «rav-pappa» then decide ((words.drop 5).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 15).take 6 = ["הכא", "נמי", "הא", "אוסיף", "לה", "מידי"]) ∧
    (cancels true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 25).take 10 = ["שני", "שטרות", "היוצאין", "בזה", "אחר", "זה", "ביטל", "שני", "את", "הראשון"]) ∧
    (cancels a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SecondDeedAddsAPalm
