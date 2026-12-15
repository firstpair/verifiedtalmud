import VerifiedTalmud.Catalog
/-! 49a:4. The aligned explanation of Rav Hisda’s citation distinguishes holding from walking with the blood. Model the bench comparison as holding the bowls in place. This tests the proposed reading of the verse. -/
namespace Talmud.TheStationaryBearersAndTheVerse
open Catalog

def words : List String := ["בתר", "דשמעה", "הדר", "אותבה", "והא", "רב", "חסדא", "קרא", "קאמר", "דעבוד", "מעשה", "איצטבא"]

abbrev convey (holds walks : Bool) := holds && walks

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 5).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 4).take 5 = ["והא", "רב", "חסדא", "קרא", "קאמר"]) ∧
    (convey true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 9).take 3 = ["דעבוד", "מעשה", "איצטבא"]) ∧
    (∃ h : Bool, h = true ∧ convey h false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheStationaryBearersAndTheVerse
