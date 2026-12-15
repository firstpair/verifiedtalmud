import VerifiedTalmud.Catalog
/-! 90b:21. The flags mark that the dead have become dust and that resurrection rests on divine power. The emperor assumes dust cannot live; with divine power it can. Rabban Gamliel; the emperor himself is left unnamed. With divine power even dust lives. -/
namespace Talmud.CaesarAsksAboutTheDust
open Catalog

def words : List String := ["א\"ל", "קיסר", "לרבן", "גמליאל", "אמריתו", "דשכבי", "חיי", "הא", "הוו", "עפרא", "ועפרא", "מי", "קא", "חיי"]

abbrev revives (dust divinePower : Bool) : Bool := !dust || divinePower
abbrev answerer : Person := «rabban-gamliel»

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 2).take 2 = ["לרבן", "גמליאל"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 4).take 6 = ["אמריתו", "דשכבי", "חיי", "הא", "הוו", "עפרא"]) ∧
    (revives true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 1).take 3 = ["קיסר", "לרבן", "גמליאל"]) ∧
    (answerer = «rabban-gamliel» ∧ revives true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CaesarAsksAboutTheDust
