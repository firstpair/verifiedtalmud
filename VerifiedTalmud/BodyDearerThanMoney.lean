import VerifiedTalmud.Catalog
/-! 25a:12–13. The phrases are numbered 1 “with all your soul” and 2 “with all your might”. For one whose body is dearer, the first phrase is said. Kinds are 0 idolatry, 1 forbidden relations, 2 any other forbidden benefit. One may heal with anything except the first two. -/
namespace Talmud.BodyDearerThanMoney
open Catalog

def paragraph12 : List String := ["אלא", "לומר", "לך", "אם", "יש", "אדם", "שגופו", "חביב", "עליו", "מממונו", "לכך", "נאמר", "בכל", "נפשך", "ויש", "אדם", "שממונו", "חביב", "עליו", "מגופו", "לכך", "נאמר", "בכל", "מאודך"]
def paragraph13 : List String := ["כי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "בכל", "מתרפאין", "חוץ", "מע\"ז", "וגילוי", "עריות"]

def words : List String := paragraph12 ++ paragraph13
abbrev verseFor (bodyDearer : Bool) (verses : Nat) : Nat := if bodyDearer then verses - 1 else verses
abbrev mayHealWith (forbiddenKind : Nat) : Bool := decide (2 ≤ forbiddenKind)

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 25).take 2 = ["אתא", "רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 11 = ["אם", "יש", "אדם", "שגופו", "חביב", "עליו", "מממונו", "לכך", "נאמר", "בכל", "נפשך"]) ∧
    (verseFor true 2 = 1 ∧ verseFor false 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 5 = ["רבי", "יוחנן", "בכל", "מתרפאין", "חוץ"]) ∧
    (mayHealWith 0 = false ∧ mayHealWith 1 = false ∧ mayHealWith 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BodyDearerThanMoney
