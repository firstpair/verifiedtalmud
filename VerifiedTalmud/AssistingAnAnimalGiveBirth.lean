import VerifiedTalmud.Catalog
/-! 128b:14–15. The flags mark holding the newborn, pressing the flesh to deliver it, and Rav Naḥman’s view. Rav Yehuda allows holding the newborn so it does not fall; Rav Naḥman allows pressing the flesh as well. The baraita describes assisting as holding the newborn, as Rav Yehuda says; without Rav Naḥman’s view pressing the flesh is not allowed. -/
namespace Talmud.AssistingAnAnimalGiveBirth
open Catalog

def paragraph14 : List String := ["גמ׳", "כיצד", "מסעדין", "רב", "יהודה", "אמר", "אוחז", "את", "הולד", "שלא", "יפול", "לארץ", "רב", "נחמן", "אמר", "דוחק", "בבשר", "כדי", "שיצא", "הולד"]
def paragraph15 : List String := ["תניא", "כוותיה", "דרב", "יהודה", "כיצד", "מסעדין", "אוחזין", "את", "הולד", "שלא", "יפול", "לארץ", "ונופח", "לו", "בחוטמו", "ונותן", "לו", "דד", "לתוך", "פיו", "כדי", "שינק"]

def words : List String := paragraph14 ++ paragraph15
abbrev mayAssist (holdsNewborn pressesFlesh ravNahmansView : Bool) : Bool := holdsNewborn || (ravNahmansView && pressesFlesh)

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["רב", "יהודה", "אמר"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 12).take 3 = ["רב", "נחמן", "אמר"]) else
  false

theorem textualCase (p v : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 8 = ["רב", "נחמן", "אמר", "דוחק", "בבשר", "כדי", "שיצא", "הולד"]) ∧
    (mayAssist true p v = true ∧ mayAssist false true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases v <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 20).take 4 = ["תניא", "כוותיה", "דרב", "יהודה"]) ∧
    (mayAssist false true false = false ∧ mayAssist true p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AssistingAnAnimalGiveBirth
