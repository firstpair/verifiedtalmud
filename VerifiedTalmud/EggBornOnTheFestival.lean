import VerifiedTalmud.Catalog
/-! 3b:5. The flags mark doubt and mixture into a thousand. A doubtful egg is forbidden. The flag marks doubt. Even mixed into a thousand, all are forbidden. -/
namespace Talmud.EggBornOnTheFestival
open Catalog

def words : List String := ["אבל", "כופה", "עליה", "את", "הכלי", "בשביל", "שלא", "תשבר", "וספיקא", "אסורה", "ואם", "נתערבה", "באלף", "כולן", "אסורות"]

abbrev forbidden (doubt mixedInThousand : Bool) : Bool := doubt || mixedInThousand

theorem textualCase (m : Bool) :
    ((words.drop 8).take 2 = ["וספיקא", "אסורה"]) ∧
    (forbidden true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (d : Bool) :
    ((words.drop 10).take 5 = ["ואם", "נתערבה", "באלף", "כולן", "אסורות"]) ∧
    (forbidden d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.EggBornOnTheFestival
