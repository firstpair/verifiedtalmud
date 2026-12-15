import VerifiedTalmud.Catalog
/-! 55a:8–9. The first flag marks a part created with the person, the second that it grows back. Rav Adda bar Ahava’s first comparison to bone (whatever was created with him) would make hair and nails impure, but they are pure. He is not named: the catalog has two entries for Rav Adda bar Ahava and the passage does not settle which. The flags are as before. His revised rule: like bone, a part is impure when it was created with him and its stump does not grow back; teeth were not created with him, and hair and nails grow back. -/
namespace Talmud.LikeABoneCreatedWithHim
open Catalog

def paragraph8 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "דומיא", "דעצם", "מה", "עצם", "שנברא", "עמו", "אף", "כל", "שנברא", "עמו", "והאיכא", "שער", "וצפורן", "שנבראו", "עמו", "וטהורין"]
def paragraph9 : List String := ["אלא", "אמר", "רב", "אדא", "בר", "אהבה", "דומיא", "דעצם", "מה", "עצם", "שנברא", "עמו", "ואין", "גזעו", "מחליף", "אף", "כל", "שנברא", "עמו", "ואין", "גזעו", "מחליף", "יצאו", "השינים", "שלא", "נבראו", "עמו", "יצאו", "שער", "וצפורן", "שאף", "על", "פי", "שנבראו", "עמו", "גזעו", "מחליף"]

def words : List String := paragraph8 ++ paragraph9
abbrev firstRule (createdWithHim _regrows : Bool) : Bool := createdWithHim
abbrev likeBone (createdWithHim regrows : Bool) := createdWithHim && !regrows

theorem textualCase (r : Bool) :
    ((words.drop 15).take 6 = ["והאיכא", "שער", "וצפורן", "שנבראו", "עמו", "וטהורין"]) ∧
    (firstRule true r = true ∧ likeBone true true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r c : Bool) :
    ((words.drop 29).take 7 = ["מה", "עצם", "שנברא", "עמו", "ואין", "גזעו", "מחליף"]) ∧
    (likeBone true false = true ∧ likeBone false r = false ∧ likeBone c true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases c <;> decide

end Talmud.LikeABoneCreatedWithHim
