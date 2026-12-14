import VerifiedTalmud.Catalog
/-! 21a:20–21. The first flag says the Hebrew slave was sold to a gentile, the second that a verse explicitly gives his relatives redemption. The baraita includes houses and a Hebrew slave; an inclusion is needed for any case not explicit. For a slave sold to a gentile the verse says explicitly “his uncle or his uncle’s son shall redeem him”, so no inclusion is needed for him. -/
namespace Talmud.ExplicitRedemptionOfASlaveSoldToAGentile
open Catalog

def paragraph20 : List String := ["תא", "שמע", "בכל", "גאולה", "תתנו", "לרבות", "בתים", "ועבד", "עברי", "מאי", "לאו", "בתי", "ערי", "חומה", "ועבד", "עברי", "הנמכר", "לישראל", "לא", "עבד", "עברי", "הנמכר", "לעובד", "כוכבים"]
def paragraph21 : List String := ["עבד", "עברי", "הנמכר", "לעובד", "כוכבים", "בהדיא", "כתיב", "ביה", "(ויקרא", "כה,", "מט)", "או", "דודו", "או", "בן", "דודו", "יגאלנו"]

def words : List String := paragraph20 ++ paragraph21
abbrev neededInclusion (soldToGentile explicitVerse : Bool) : Bool := !(soldToGentile && explicitVerse)

theorem textualCase (e : Bool) :
    ((words.drop 2).take 7 = ["בכל", "גאולה", "תתנו", "לרבות", "בתים", "ועבד", "עברי"]) ∧
    (neededInclusion false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 35).take 6 = ["או", "דודו", "או", "בן", "דודו", "יגאלנו"]) ∧
    (neededInclusion true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExplicitRedemptionOfASlaveSoldToAGentile
