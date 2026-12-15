import VerifiedTalmud.Catalog
/-! 74a:15. The flags mark that the clay vessels are finished and that payment is in advance. Rabbi Meir allows fixing the price only once they are made, so an advance before then is excluded. The flags mark that he follows Rabbi Yosei and that the clay had been brought in. In Ameimar’s place clay was scarce, so only once it was brought did he rely on it and pay. -/
namespace Talmud.AmeimarPaysWhenTheClayArrives
open Catalog

def words : List String := ["אמימר", "יהיב", "זוזי", "מכי", "מעיילי", "עפרא", "כמאן", "אי", "כר'", "מאיר", "האמר", "עד", "שיעשו", "אי", "כרבי", "יוסי", "האמר", "אע\"פ", "שאין", "לזה", "יש", "לזה", "לעולם", "כרבי", "יוסי", "ובאתריה", "דאמימר", "עשיק", "עפרא", "אי", "דמעיילי", "עפרא", "סמכא", "דעתיה", "ויהיב", "להו", "זוזי", "ואי", "לא", "לא", "סמכא", "דעתיה:"]

abbrev priceByMeir (finished advance : Bool) : Bool := finished || !advance
abbrev paysEarly (followsYose clayBrought : Bool) : Bool := followsYose && clayBrought

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 1 = ["אמימר"]) else
  if p = «rabbi-meir» then decide ((words.drop 9).take 1 = ["מאיר"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 1 = ["יוסי"]) else
  false

theorem textualCase (f a : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 6 = ["אי", "כר'", "מאיר", "האמר", "עד", "שיעשו"]) ∧
    (priceByMeir f a = false ↔ f = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases a <;> decide

theorem consequence (y c : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 22).take 3 = ["לעולם", "כרבי", "יוסי"]) ∧
    (paysEarly y c = true ↔ y = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases c <;> decide

end Talmud.AmeimarPaysWhenTheClayArrives
