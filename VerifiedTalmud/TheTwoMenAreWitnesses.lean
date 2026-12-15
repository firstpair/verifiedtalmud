import VerifiedTalmud.Catalog
/-! 30a:5–6. The first flag marks that the litigants are mentioned separately (“between whom the controversy is”), the second that the verse speaks of two men. With the litigants named apart, the two men are the witnesses, and women do not testify. The first flag marks the same word “two” in both places, the second that the other verse speaks of witnesses. By the verbal analogy, here too it speaks of witnesses. -/
namespace Talmud.TheTwoMenAreWitnesses
open Catalog

def paragraph5 : List String := ["אתה", "אומר", "בעדים", "או", "אינו", "אלא", "בבעלי", "דינין", "כשהוא", "אומר", "(דברים", "יט,", "יז)", "אשר", "להם", "הריב", "הרי", "בעלי", "דינין", "אמור", "הא", "מה", "אני", "מקיים", "ועמדו", "שני", "האנשים", "בעדים", "הכתוב", "מדבר", "ואם", "נפשך", "לומר", "נאמר", "כאן", "שני", "ונאמר", "להלן", "(דברים", "יט,", "יז)", "שני", "מה", "להלן", "בעדים", "אף", "כאן", "בעדים"]
def paragraph6 : List String := ["מאי", "אם", "נפשך", "לומר", "וכי", "תימא", "מדלא", "כתב", "ואשר", "להם", "הריב", "כוליה", "קרא", "בבעלי", "דינין", "משתעי", "נאמר", "כאן", "שני", "ונאמר", "להלן", "שני", "מה", "להלן", "בעדים", "אף", "כאן", "בעדים"]

def words : List String := paragraph5 ++ paragraph6
abbrev twoMenAreWitnesses (litigantsNamedSeparately twoMentioned : Bool) : Bool := litigantsNamedSeparately && twoMentioned
abbrev sameAsThere (sameWord thereWitnesses : Bool) : Bool := sameWord && thereWitnesses

theorem textualCase (t : Bool) :
    ((words.drop 16).take 4 = ["הרי", "בעלי", "דינין", "אמור"]) ∧
    (twoMenAreWitnesses true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 42).take 6 = ["מה", "להלן", "בעדים", "אף", "כאן", "בעדים"]) ∧
    (sameAsThere true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TheTwoMenAreWitnesses
