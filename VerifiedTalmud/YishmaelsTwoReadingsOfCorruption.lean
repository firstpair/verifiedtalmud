import VerifiedTalmud.Catalog
/-! 23a:1–2. The list preserves the order of the two categories in the cited teaching. The text returns to the first category before quoting Genesis. The second remains a separate member of the pair. -/
namespace Talmud.YishmaelsTwoReadingsOfCorruption
open Catalog

def paragraph1 : List String := ["כי", "איצטריך", "קרא", "למעוטי", "נרבע", "ונעבד"]
def paragraph2 : List String := ["סלקא", "דעתך", "אמינא", "הואיל", "וכתיב", "(ויקרא", "כב,", "כה)", "כי", "משחתם", "בהם", "מום", "בם", "ותנא", "דבי", "רבי", "ישמעאל", "כל", "מקום", "שנאמר", "השחתה", "אינו", "אלא", "דבר", "ערוה", "ועבודת", "כוכבים", "דבר", "ערוה", "דכתיב", "(בראשית", "ו,", "יב)", "כי", "השחית", "כל", "בשר", "את", "דרכו", "על", "הארץ"]

def words : List String := paragraph1 ++ paragraph2
inductive Ground where | sexualTransgression | idolatry deriving DecidableEq
abbrev grounds := [Ground.sexualTransgression,.idolatry]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 21).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 4 = ["ותנא", "דבי", "רבי", "ישמעאל"] ∧
     (words.drop 27).take 6 = ["אינו", "אלא", "דבר", "ערוה", "ועבודת", "כוכבים"]) ∧
    (grounds.Nodup ∧ grounds.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 33).take 3 = ["דבר", "ערוה", "דכתיב"] ∧
     (words.drop 39).take 8 = ["כי", "השחית", "כל", "בשר", "את", "דרכו", "על", "הארץ"]) ∧
    (grounds.head? = some .sexualTransgression ∧ grounds.drop 1 = [.idolatry]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YishmaelsTwoReadingsOfCorruption
