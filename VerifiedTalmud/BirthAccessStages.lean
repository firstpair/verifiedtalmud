import VerifiedTalmud.Catalog
/-! 74b:13. Abaye’s two milestones after childbirth, holding the other purity requirements fixed. -/
namespace Talmud.BirthAccessStages
open Catalog

def words : List String := ["אמר", "אביי", "תרי", "קראי", "כתיבי", "ביולדת", "כתיב", "(ויקרא", "יב,", "ד)", "עד", "מלאת", "ימי", "טהרה", "כיון", "שמלאו", "ימיה", "טהרה", "וכתיב", "וכפר", "עליה", "הכהן", "וטהרה", "הא", "כיצד", "כאן", "לתרומה", "כאן", "לקדשים"]

def named (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false
def eligible (sacred days offering : Bool) := days && (!sacred || offering)

theorem difference (d o : Bool) :
    named «abaye» = true ∧
    (words.drop 14).take 4 = ["כיון", "שמלאו", "ימיה", "טהרה"] ∧
    (words.drop 19).take 4 = ["וכפר", "עליה", "הכהן", "וטהרה"] ∧
    (eligible false d o ≠ eligible true d o ↔ d = true ∧ o = false) := by
  cases d <;> cases o <;> decide

theorem ordered (d o : Bool) :
    named «abaye» = true ∧
    (words.drop 25).take 4 = ["כאן", "לתרומה", "כאן", "לקדשים"] ∧
    (eligible true d o = true → eligible false d o = true) := by
  cases d <;> cases o <;> decide

end Talmud.BirthAccessStages
