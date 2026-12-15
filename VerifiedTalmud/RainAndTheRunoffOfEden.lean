import VerifiedTalmud.Catalog
/-! 10a:7–8. Separate Rabbi Yehoshua’s upper waters from Rabbi Eliezer’s general reading of divine handiwork. Use sixty tarkav per kor as in the aligned account and assume proportional runoff for the analogy. -/
namespace Talmud.RainAndTheRunoffOfEden
open Catalog

def paragraph7 : List String := ["כמאן", "אזלא", "הא", "דתניא", "מים", "העליונים", "במאמר", "הם", "תלוים", "ופירותיהן", "מי", "גשמים", "שנאמר", "(תהלים", "קד,", "יג)", "מפרי", "מעשיך", "תשבע", "הארץ", "כמאן", "כר'", "יהושע", "ור'", "אליעזר", "ההוא", "במעשה", "ידיו", "של", "הקב\"ה", "הוא", "דכתיב"]
def paragraph8 : List String := ["אריב\"ל", "כל", "העולם", "כולו", "מתמצית", "גן", "עדן", "הוא", "שותה", "שנאמר", "(בראשית", "ב,", "י)", "ונהר", "יוצא", "מעדן", "וגו'", "תנא", "מתמצית", "בית", "כור", "שותה", "תרקב:"]

def words : List String := paragraph7 ++ paragraph8
abbrev reading (upperWaters : Bool) := if upperWaters then «rabbi-yehoshua-b-hananyah» else «rabbi-eliezer-b-hyrcanus»
abbrev sourceArea (watered : Nat) := 60 * watered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 22).take 1 = ["יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 1 = ["אליעזר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 32).take 1 = ["אריב\"ל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 9).take 3 = ["ופירותיהן", "מי", "גשמים"] ∧
     (words.drop 20).take 12 = ["כמאן", "כר'", "יהושע", "ור'", "אליעזר", "ההוא", "במעשה", "ידיו", "של", "הקב\"ה", "הוא", "דכתיב"]) ∧
    (reading true ≠ reading false ∧ reading true ≠ «rabbi-yehoshua-b-levi») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (eden world : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 33).take 8 = ["כל", "העולם", "כולו", "מתמצית", "גן", "עדן", "הוא", "שותה"] ∧
     (words.drop 50).take 5 = ["מתמצית", "בית", "כור", "שותה", "תרקב:"]) ∧
    (eden = sourceArea world → eden - world = 59 * world) := by
  refine ⟨by decide, ?_⟩
  unfold sourceArea
  omega

end Talmud.RainAndTheRunoffOfEden
