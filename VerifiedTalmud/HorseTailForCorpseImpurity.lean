import VerifiedTalmud.Catalog
/-! 64a:14–15. Extending the class of items for impurity that lasts until evening, which is common, does not show the same for seven-day corpse impurity, which is rarer. The first flag marks seven-day impurity; the second that a verbal analogy is available. The repeated words garment and leather, stated of creeping animals and of corpses, form a verbal analogy, so items from a horse’s or cow’s tail are included for corpse impurity too. -/
namespace Talmud.HorseTailForCorpseImpurity
open Catalog

def paragraph14 : List String := ["הן", "אם", "הרבה", "בטומאת", "ערב", "שהיא", "מרובה", "נרבה", "בטומאת", "שבעה", "שהיא", "מועטת"]
def paragraph15 : List String := ["תלמוד", "לומר", "בגד", "ועור", "בגד", "ועור", "לגזירה", "שוה", "נאמר", "בגד", "ועור", "בשרץ", "ונאמר", "בגד", "ועור", "במת", "מה", "בגד", "ועור", "האמור", "בשרץ", "עשה", "דבר", "הבא", "מזנב", "הסוס", "ומזנב", "הפרה", "כמעשה", "עזים", "אף", "בגד", "ועור", "האמור", "במת", "עשה", "דבר", "הבא", "מזנב", "הסוס", "ומזנב", "הפרה", "כמעשה", "עזים"]

def words : List String := paragraph14 ++ paragraph15
abbrev includesHorseTail (sevenDay analogy : Bool) := analogy || !sevenDay

theorem textualCase (a : Bool) :
    ((words.drop 1).take 11 = ["אם", "הרבה", "בטומאת", "ערב", "שהיא", "מרובה", "נרבה", "בטומאת", "שבעה", "שהיא", "מועטת"]) ∧
    (includesHorseTail true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (s : Bool) :
    ((words.drop 14).take 6 = ["בגד", "ועור", "בגד", "ועור", "לגזירה", "שוה"]) ∧
    (includesHorseTail s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HorseTailForCorpseImpurity
