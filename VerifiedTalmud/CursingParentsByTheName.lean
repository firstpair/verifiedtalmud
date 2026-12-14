import VerifiedTalmud.Catalog
/-! 36a:17–19. The flag marks a curse that uses the divine name. Code the identified view as 1. Rabbi Yannai speaks about the next clause, which he says all accept. -/
namespace Talmud.CursingParentsByTheName
open Catalog

def paragraph17 : List String := ["והמקלל", "אביו", "ואמו", "וכו':", "מאן", "חכמים"]
def paragraph18 : List String := ["רבי", "מנחם", "בר", "יוסי", "דתניא", "רבי", "מנחם", "בר", "יוסי", "אומר", "(ויקרא", "כד,", "טז)", "בנקבו", "שם", "יומת", "מה", "ת\"ל", "שם", "לימד", "על", "המקלל", "אביו", "ואמו", "שאינו", "חייב", "עד", "שיקללם", "בשם:"]
def paragraph19 : List String := ["והמקלל", "עצמו", "וחבירו", "כו':", "אמר", "רבי", "ינאי", "ודברי", "הכל"]

def words : List String := paragraph17 ++ paragraph18 ++ paragraph19
abbrev liableForParents (usedName : Bool) := usedName
abbrev opinion (p : Person) : Option Nat := if p = «rabbi-menahem-b-r-yose» then some 1 else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-menahem-b-r-yose» then decide ((words.drop 7).take 3 = ["מנחם", "בר", "יוסי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 41).take 1 = ["ינאי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-menahem-b-r-yose» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 30).take 5 = ["שאינו", "חייב", "עד", "שיקללם", "בשם:"]) ∧
    (liableForParents n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rabbi-menahem-b-r-yose» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 4).take 2 = ["מאן", "חכמים"] ∧
     (words.drop 39).take 5 = ["אמר", "רבי", "ינאי", "ודברי", "הכל"]) ∧
    (opinion «rabbi-menahem-b-r-yose» = some 1 ∧ opinion «rabbi-yannai» = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CursingParentsByTheName
