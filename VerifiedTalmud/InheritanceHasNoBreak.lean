import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 129b:7–9. On Rabbi Yoḥanan ben Beroka’s view the words are language of inheritance, which cannot be interrupted. The sender is written here as son of Rav Avya. Count each of the three matters once. -/
namespace Talmud.InheritanceHasNoBreak
open Catalog

def paragraph7 : List String := ["הא", "שלח", "רב", "אחא", "ברי'", "דרב", "עויא", "לדברי", "ר'", "יוחנן", "בן", "ברוקה", "נכסי", "לך", "ואחריך", "לפלוני", "וראשון", "ראוי", "ליורשו", "אין", "לשני", "במקום", "ראשון", "כלום", "שאין", "זה", "לשון", "מתנה", "אלא", "לשון", "ירושה", "וירושה", "אין", "לה", "הפסק"]
def paragraph8 : List String := ["תיובתא", "דכולהו", "תיובתא"]
def paragraph9 : List String := ["לימא", "נמי", "תיהוי", "תיובתיה", "דריש", "לקיש", "ותסברא", "והא", "אמר", "רבא", "הלכתא", "כותיה", "דריש", "לקיש", "בהני", "תלת"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev secondReceives (firstIsHeir : Bool) := !firstIsHeir

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-avya» then decide ((words.drop 2).take 2 = ["רב", "אחא"]) else
  if p = «rabbi-yohanan-b-berokah» then decide ((words.drop 9).take 4 = ["יוחנן", "בן", "ברוקה", "נכסי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 42).take 2 = ["דריש", "לקיש"]) else
  if p = «rava» then decide ((words.drop 46).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rav-aha-b-avya» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 31).take 4 = ["וירושה", "אין", "לה", "הפסק"]) ∧
    (secondReceives h = false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rav-aha-b-avya» = true ∧
     inPassage «rabbi-yohanan-b-berokah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rava» = true ∧
     (words.drop 52).take 2 = ["בהני", "תלת"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.InheritanceHasNoBreak
