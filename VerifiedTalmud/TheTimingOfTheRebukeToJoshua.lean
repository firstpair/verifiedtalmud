import VerifiedTalmud.Catalog
/-! 3a:21. Read the time contrast as selecting the current omission from the two mentioned to Joshua. Distinguish the figure in the verse from Yohanan, introduced only at the paragraph boundary. -/
namespace Talmud.TheTimingOfTheRebukeToJoshua
open Catalog

def words : List String := ["אמר", "לו", "אמש", "בטלתם", "תמיד", "של", "בין", "הערבים", "ועכשיו", "בטלתם", "תלמוד", "תורה", "אמר", "לו", "על", "איזה", "מהן", "באת", "אמר", "לו", "עתה", "באתי", "מיד", "(יהושע", "ח,", "ט)", "וילן", "יהושע", "בלילה", "ההוא", "בתוך", "העמק", "אמר", "רבי", "יוחנן"]

abbrev recipient := «joshua»
abbrev nextSpeaker := «rabbi-yochanan-b-napacha»
inductive Omission where | offering | study deriving DecidableEq
abbrev current (o : Omission) := o == .study

def inPassage (p : Person) : Bool :=
  if p = «joshua» then decide ((words.drop 27).take 1 = ["יהושע"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (o : Omission) :
    (inPassage «joshua» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 10 = ["אמש", "בטלתם", "תמיד", "של", "בין", "הערבים", "ועכשיו", "בטלתם", "תלמוד", "תורה"] ∧
     (words.drop 20).take 2 = ["עתה", "באתי"]) ∧
    (recipient = «joshua» ∧ (current o = true ↔ o = .study)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence  :
    (inPassage «joshua» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 9 = ["וילן", "יהושע", "בלילה", "ההוא", "בתוך", "העמק", "אמר", "רבי", "יוחנן"]) ∧
    (recipient ≠ nextSpeaker ∧ nextSpeaker = «rabbi-yochanan-b-napacha» ∧ words.reverse.take 3 = ["יוחנן","רבי","אמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTimingOfTheRebukeToJoshua
