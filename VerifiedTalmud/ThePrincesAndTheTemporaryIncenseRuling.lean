import VerifiedTalmud.Catalog
/-! 50a:17. Rav Pappa identifies the instance. Model the express temporary ruling as a separate sufficient ground for that instance. Keep the special dispensation fixed. The instance is compatible with either value for general permission. -/
namespace Talmud.ThePrincesAndTheTemporaryIncenseRuling
open Catalog

def words : List String := ["ת\"ר", "זהו", "קטרת", "שעלתה", "ליחיד", "על", "מזבח", "החיצון", "והוראת", "שעה", "היתה", "היכא", "אמר", "רב", "פפא", "בנשיאים"]

abbrev accounted108 (standing temporary : Bool) := standing || temporary

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 13).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 7 = ["ליחיד", "על", "מזבח", "החיצון", "והוראת", "שעה", "היתה"] ∧
     (words.drop 12).take 4 = ["אמר", "רב", "פפא", "בנשיאים"]) ∧
    (accounted108 false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 8).take 3 = ["והוראת", "שעה", "היתה"] ∧
     (words.drop 15).take 1 = ["בנשיאים"]) ∧
    (accounted108 s true = accounted108 (!s) true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ThePrincesAndTheTemporaryIncenseRuling
