import VerifiedTalmud.Catalog
/-! 39b:12. The first flag says the mouth of Gehinnom already exists, the second that it is near the place of Korah’s company. Moses asked only that an existing mouth be brought near. The first flag says the request is for a new creation, the second that the mouth already existed. A new creation where none existed would contradict Ecclesiastes. The passage names no one. -/
namespace Talmud.NothingNewUnderTheSunAndKorah
open Catalog

def words : List String := ["אלא", "הכי", "קאמר", "אי", "איברי", "ליה", "פומא", "מוטב", "ואם", "לא", "יברא", "ה'", "והכתיב", "(קהלת", "א,", "ט)", "אין", "כל", "חדש", "תחת", "השמש", "הכי", "קאמר", "אי", "הכא", "לא", "מקרב", "פומא", "להכא", "ליקרב"]

abbrev relocationRequested (mouthExists mouthNear : Bool) := mouthExists && !mouthNear
abbrev contradictsKohelet (newCreation mouthExists : Bool) := newCreation && !mouthExists

theorem textualCase (e n : Bool) :
    ((words.drop 23).take 7 = ["אי", "הכא", "לא", "מקרב", "פומא", "להכא", "ליקרב"]) ∧
    (relocationRequested e n = true ↔ e = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases n <;> decide

theorem consequence (c e : Bool) :
    ((words.drop 12).take 9 = ["והכתיב", "(קהלת", "א,", "ט)", "אין", "כל", "חדש", "תחת", "השמש"]) ∧
    (contradictsKohelet c e = true ↔ c = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.NothingNewUnderTheSunAndKorah
