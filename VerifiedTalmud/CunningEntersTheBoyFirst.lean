import VerifiedTalmud.Catalog
/-! 45b:13. The flags mark following Rabbi Shimon ben Elazar and the boy’s being often at his teacher’s house. He explains Rabbi Shimon ben Elazar, against Rabbi Yehuda HaNasi, for whom girls mature first. -/
namespace Talmud.CunningEntersTheBoyFirst
open Catalog

def words : List String := ["ור\"ש", "בן", "אלעזר", "מ\"ט", "אמר", "רב", "שמואל", "בר", "רב", "יצחק", "מתוך", "שהתינוק", "מצוי", "בבית", "רבו", "נכנסת", "בו", "ערמומית", "תחלה"]

abbrev boyMaturesFirst (followsShimonBenElazar atTeachersHouse : Bool) := followsShimonBenElazar && atTeachersHouse
abbrev explains (p : Person) : Option Person := if p = «rabbi-shmuel-b-yitzhak» then some «rabbi-shimon-b-elazar» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 0).take 3 = ["ור\"ש", "בן", "אלעזר"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 5).take 5 = ["רב", "שמואל", "בר", "רב", "יצחק"]) else
  false

theorem textualCase (s t : Bool) :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 10).take 9 = ["מתוך", "שהתינוק", "מצוי", "בבית", "רבו", "נכנסת", "בו", "ערמומית", "תחלה"]) ∧
    (boyMaturesFirst s t = true ↔ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 0).take 4 = ["ור\"ש", "בן", "אלעזר", "מ\"ט"]) ∧
    (explains «rabbi-shmuel-b-yitzhak» = some «rabbi-shimon-b-elazar») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CunningEntersTheBoyFirst
