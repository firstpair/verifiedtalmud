import VerifiedTalmud.Catalog
/-! 84a:15. The first flag marks Rabbi Yoḥanan being offended, the second that Reish Lakish’s fate was bound to him. When Rabbi Yoḥanan was hurt, Reish Lakish weakened. The first flag marks the orphans, the second the widows. He cited the verse that God keeps the orphans alive and the widows may trust in Him, answering both pleas. -/
namespace Talmud.FatherlessOnesILeaveAlive
open Catalog

def words : List String := ["חלש", "דעתיה", "דרבי", "יוחנן", "חלש", "ריש", "לקיש", "אתאי", "אחתיה", "קא", "בכיא", "אמרה", "ליה", "עשה", "בשביל", "בני", "אמר", "לה", "(ירמיהו", "מט,", "יא)", "עזבה", "יתומיך", "אני", "אחיה", "עשה", "בשביל", "אלמנותי", "אמר", "לה", "(ירמיהו", "מט,", "יא)", "ואלמנותיך", "עלי", "תבטחו"]

abbrev fellIll (yohananOffended bound : Bool) : Bool := yohananOffended && bound
abbrev answered (orphans widows : Bool) : Bool := orphans && widows

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 5).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 7 = ["חלש", "דעתיה", "דרבי", "יוחנן", "חלש", "ריש", "לקיש"]) ∧
    (fellIll true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 21).take 4 = ["עזבה", "יתומיך", "אני", "אחיה"]) ∧
    (answered true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FatherlessOnesILeaveAlive
