import VerifiedTalmud.Catalog
/-! 25b:19–21. A case included in a general rule and taken out to be judged by a new rule keeps only its novelty; the second flag marks that it was taken out for a new rule. Abaye: Rav concedes he is exempt, since the opposite oath, “I do not know”, is not an oath on an utterance; the second flag marks that the opposite would count. -/
namespace Talmud.OnlyItsNoveltyAndTheConcededOath
open Catalog

def paragraph19 : List String := ["רבא", "אמר", "משום", "דהוה", "דבר", "שבכלל", "ויצא", "לידון", "בדבר", "החדש", "אין", "לך", "בו", "אלא", "חידושו", "בלבד"]
def paragraph20 : List String := ["מכלל", "דאביי", "סבר", "איתה", "לשבועה", "בעולם"]
def paragraph21 : List String := ["והאמר", "אביי", "מודה", "רב", "באומר", "לחבירו", "שבועה", "שאני", "יודע", "לך", "עדות", "ואשתכח", "דלא", "ידע", "ליה", "דפטור", "הואיל", "וליתיה", "באיני", "יודע", "לך", "עדות"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev onlyNovelty (inGeneral leftForNewRule : Bool) := inGeneral && leftForNewRule
abbrev liableUtterance (falseOath oppositeIsUtterance : Bool) := falseOath && oppositeIsUtterance

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["רבא", "אמר", "משום"]) else
  if p = «abaye» then decide ((words.drop 16).take 2 = ["מכלל", "דאביי"]) else
  if p = «rav» then decide ((words.drop 24).take 3 = ["מודה", "רב", "באומר"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 6 = ["אין", "לך", "בו", "אלא", "חידושו", "בלבד"]) ∧
    (onlyNovelty true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav» = true ∧
     (words.drop 24).take 9 = ["מודה", "רב", "באומר", "לחבירו", "שבועה", "שאני", "יודע", "לך", "עדות"]) ∧
    (liableUtterance f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.OnlyItsNoveltyAndTheConcededOath
