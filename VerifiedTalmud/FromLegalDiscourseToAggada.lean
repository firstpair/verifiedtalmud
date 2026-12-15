import VerifiedTalmud.Catalog
/-! 7a:6–7. Track the two requests in order. The citation of Rabbi Yohanan begins the aggadic reply. Treat eating and cutting as figurative labels for the contrasting responses to a teacher in the homily. -/
namespace Talmud.FromLegalDiscourseToAggada
open Catalog

def paragraph6 : List String := ["א\"ל", "ר'", "ירמיה", "לר'", "זירא", "ליתי", "מר", "ליתני", "א\"ל", "חלש", "לבאי", "ולא", "יכילנא", "לימא", "מר", "מילתא", "דאגדתא", "א\"ל", "הכי", "אמר", "ר'", "יוחנן", "מאי", "דכתיב", "(דברים", "כ,", "יט)", "כי", "האדם", "עץ", "השדה", "וכי", "אדם", "עץ", "שדה", "הוא"]
def paragraph7 : List String := ["אלא", "משום", "דכתיב", "(דברים", "כ,", "יט)", "כי", "ממנו", "תאכל", "ואותו", "לא", "תכרת", "וכתיב", "אותו", "תשחית", "וכרת", "הא", "כיצד", "אם", "ת\"ח", "הגון", "הוא", "ממנו", "תאכל", "ואותו", "לא", "תכרת", "ואם", "לאו", "אותו", "תשחית", "וכרת"]

def words : List String := paragraph6 ++ paragraph7
inductive Request where | legal | aggada deriving DecidableEq
abbrev fulfilled (r : Request) := r = .aggada
abbrev reading (worthy : Bool) := (worthy, !worthy)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["ר'", "ירמיה"]) else
  if p = «rav-zera» then decide ((words.drop 3).take 2 = ["לר'", "זירא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 3 = ["אמר", "ר'", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 4 = ["חלש", "לבאי", "ולא", "יכילנא"] ∧
     (words.drop 13).take 4 = ["לימא", "מר", "מילתא", "דאגדתא"] ∧
     (words.drop 18).take 4 = ["הכי", "אמר", "ר'", "יוחנן"]) ∧
    (¬ fulfilled .legal ∧ fulfilled .aggada) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w e c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 54).take 9 = ["אם", "ת\"ח", "הגון", "הוא", "ממנו", "תאכל", "ואותו", "לא", "תכרת"] ∧
     (words.drop 63).take 5 = ["ואם", "לאו", "אותו", "תשחית", "וכרת"]) ∧
    (reading w = (e,c) ↔ e = w ∧ c = !w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases e <;> cases c <;> decide

end Talmud.FromLegalDiscourseToAggada
