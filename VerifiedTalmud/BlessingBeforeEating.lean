import VerifiedTalmud.Catalog
/-! 35a:6–7. Whence? Hungry, all the more. -/
namespace Talmud.BlessingBeforeEating
open Catalog

def paragraph6 : List String := ["ואי", "לא", "יליף", "גזרה", "שוה", "ברכה", "מנא", "ליה", "ואי", "נמי", "יליף", "גזרה", "שוה", "אשכחן", "לאחריו", "לפניו", "מנין"]
def paragraph7 : List String := ["הא", "לא", "קשיא", "דאתיא", "בקל", "וחומר", "כשהוא", "שבע", "מברך", "כשהוא", "רעב", "לא", "כל", "שכן"]

def words : List String := paragraph6 ++ paragraph7
abbrev beforeToo3757 : Bool := true

theorem textualCase  :
    ((words.drop 13).take 4 = ["אשכחן", "לאחריו", "לפניו", "מנין"]) ∧
    (beforeToo3757 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 8 = ["כשהוא", "שבע", "מברך", "כשהוא", "רעב", "לא", "כל", "שכן"]) ∧
    (beforeToo3757 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlessingBeforeEating
