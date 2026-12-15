import VerifiedTalmud.Catalog
/-! 33a:8. Everyone agrees it is not sanctified; the dispute concerns teruma that became leavened after it was separated. The first flag is that the teruma was separated before it leavened; the second that the ruling is agreed by all. The dispute about payment concerns one who separated teruma and it then became leavened. The first flag is that the teruma was separated before it leavened; the second that the ruling is agreed by all. -/
namespace Talmud.LeavenedBreadSeparatedAsTeruma
open Catalog

def words : List String := ["אמר", "מר", "בד\"א", "במפריש", "תרומה", "והחמיצה", "אבל", "הפריש", "חמץ", "תרומה", "דברי", "הכל", "אינה", "קדושה"]

abbrev sanctified (separatedBeforeLeavening allAgree : Bool) : Bool := separatedBeforeLeavening || !allAgree

theorem textualCase (a : Bool) :
    ((words.drop 6).take 8 = ["אבל", "הפריש", "חמץ", "תרומה", "דברי", "הכל", "אינה", "קדושה"]) ∧
    (sanctified false true = false ∧ sanctified true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 2).take 4 = ["בד\"א", "במפריש", "תרומה", "והחמיצה"]) ∧
    (sanctified true false = true ∧ sanctified false a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LeavenedBreadSeparatedAsTeruma
