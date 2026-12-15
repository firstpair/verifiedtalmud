import VerifiedTalmud.Catalog
/-! 49a:20. Rabbi Yishmael transmits a teaching in his forefathers’ name. The five opening tokens establish the chain without individually identifying those ancestors. The paragraph closes with the six words quoted from Leviticus 3:3. The interpretation of the abomasum is contextual in the English edition. -/
namespace Talmud.TheAncestorsAndTheFatOnTheInnards
open Catalog

def words : List String := ["רבי", "ישמעאל", "שאמר", "משום", "אבותיו", "מאי", "היא", "דתניא", "(ויקרא", "ג,", "ג)", "את", "כל", "החלב", "אשר", "על", "הקרב"]

abbrev reporter : Person := «rabbi-yishmael-b-elisha»
abbrev verseEnding := (words.reverse.take 6).reverse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 5 = ["רבי", "ישמעאל", "שאמר", "משום", "אבותיו"]) ∧
    (reporter = «rabbi-yishmael-b-elisha» ∧ words.take 5 = ["רבי","ישמעאל","שאמר","משום","אבותיו"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 6 = ["את", "כל", "החלב", "אשר", "על", "הקרב"]) ∧
    (verseEnding = ["את","כל","החלב","אשר","על","הקרב"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAncestorsAndTheFatOnTheInnards
