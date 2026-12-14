import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 80b:13–14. The flag marks the view of Rav Aḥa of Difti, which the Gemara calls his own opinion. The model records only that the purchase is in the Land; the Gemara goes on to qualify how it is written. -/
namespace Talmud.LockedDoorSayings
open Catalog

def paragraph13 : List String := ["ודלת", "הננעלת", "לא", "במהרה", "תפתח", "מאי", "היא", "מר", "זוטרא", "אמר", "סמיכה", "רב", "אשי", "אמר", "כל", "המריעין", "לו", "לא", "במהרה", "מטיבין", "לו", "רב", "אחא", "מדיפתי", "אמר", "לעולם", "אין", "מטיבין", "לו", "ולא", "היא", "רב", "אחא", "מדיפתי", "מילתא", "דנפשיה", "הוא", "דאמר"]
def paragraph14 : List String := ["והלוקח", "בית", "בארץ", "ישראל", "כותבין", "עליו", "אונו", "אפילו", "בשבת", "בשבת", "סלקא", "דעתך"]

def words : List String := paragraph13 ++ paragraph14
abbrev everRestored (diftiView : Bool) := !diftiView
abbrev deedWritten (inTheLand onShabbat : Bool) := inTheLand

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 7).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-ashi» then decide ((words.drop 11).take 2 = ["רב", "אשי"]) else
  if p = «rav-aha-of-difti» then decide ((words.drop 21).take 3 = ["רב", "אחא", "מדיפתי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 25).take 4 = ["לעולם", "אין", "מטיבין", "לו"]) ∧
    (everRestored v = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (s : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-aha-of-difti» = true ∧
     (words.drop 42).take 5 = ["כותבין", "עליו", "אונו", "אפילו", "בשבת"]) ∧
    (deedWritten true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LockedDoorSayings
