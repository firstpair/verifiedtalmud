import VerifiedTalmud.Catalog
/-! 6b:14. The first flag says a hair was found, the second that it was in that place. Rav Yehuda: a fly is disgust, a hair there is danger. The first flag is a hair, the second a fly. Both were in the dish: a fly is beyond her control, a hair is negligence. -/
namespace Talmud.FlyInTheDishHairInThatPlace
open Catalog

def words : List String := ["אמר", "רב", "יהודה", "זבוב", "בקערה", "ונימא", "באותו", "מקום", "זבוב", "מאיסותא", "ונימא", "סכנתא", "איכא", "דאמרי", "אידי", "ואידי", "בקערה", "זבוב", "אונסא", "ונימא", "פשיעותא"]

abbrev danger (hairFound inThatPlace : Bool) : Bool := hairFound && inThatPlace
abbrev negligence (hairFound flyFound : Bool) : Bool := hairFound && !flyFound

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 8).take 4 = ["זבוב", "מאיסותא", "ונימא", "סכנתא"]) ∧
    (danger true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 14).take 7 = ["אידי", "ואידי", "בקערה", "זבוב", "אונסא", "ונימא", "פשיעותא"]) ∧
    (negligence h false = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.FlyInTheDishHairInThatPlace
