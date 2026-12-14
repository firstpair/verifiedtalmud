import VerifiedTalmud.Catalog
/-! 69a:7–9. The flags mark the Sabbatical year and a fourth-year vineyard. Only then, when the fruit is ownerless; in other years “let the wicked gorge and die”. He is taken as Rabban Shimon ben Gamliel of the Mishna, the second of the name. The flags mark coins set aside and grapes picked by passersby. Whatever is picked is redeemed by the coins. -/
namespace Talmud.PiousCoinsForFourthYearGrapes
open Catalog

def paragraph7 : List String := ["אמר", "רבן", "שמעון", "בן", "גמליאל", "בד\"א", "בשביעית", "דהפקר", "נינהו"]
def paragraph8 : List String := ["אבל", "בשאר", "שני", "שבוע", "הלעיטהו", "לרשע", "וימות"]
def paragraph9 : List String := ["והצנועין", "מניחין", "את", "המעות", "ואומרים", "כל", "הנלקט", "מזה", "מחולל", "על", "המעות", "הללו"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev marked (seventhYear fourthYearVine : Bool) : Bool := seventhYear && fourthYearVine
abbrev desacralized (coinsSet picked : Bool) : Bool := coinsSet && picked

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 1).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (s v : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 6).take 3 = ["בשביעית", "דהפקר", "נינהו"]) ∧
    (marked s v = true ↔ s = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases v <;> decide

theorem consequence (c p : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 21).take 7 = ["כל", "הנלקט", "מזה", "מחולל", "על", "המעות", "הללו"]) ∧
    (desacralized c p = true ↔ c = true ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.PiousCoinsForFourthYearGrapes
