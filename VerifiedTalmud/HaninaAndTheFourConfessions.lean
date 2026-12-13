import VerifiedTalmud.Catalog
/-! 3a:7–8. Each occurrence is immediately preceded by the word seven. The four repeated services therefore account for twenty-eight blessings before the evening discussion. The two supporting passages differ in subject. Count actual occurrences of the four-word conclusion in the combined text, independently of the citation of the conclusions. -/
namespace Talmud.HaninaAndTheFourConfessions
open Catalog

def paragraph7 : List String := ["תא", "שמע", "אור", "של", "יום", "הכפורים", "מתפלל", "שבע", "ומתודה", "שחרית", "מתפלל", "שבע", "ומתודה", "במוסף", "מתפלל", "שבע", "ומתודה", "במנחה", "מתפלל", "שבע", "ומתודה", "בערבית", "מתפלל", "מעין", "שמונה", "עשר", "ר'", "חנינא", "בן", "גמליאל", "אומר", "משום", "אבותיו", "מתפלל", "שמונה", "עשר", "שלימות", "מפני", "שצריך", "לומר", "הבדלה", "בחונן", "הדעת", "אלמא", "אור", "אורתא", "הוא", "שמע", "מינה"]
def paragraph8 : List String := ["תא", "שמע", "דתני", "דבי", "שמואל", "לילי", "ארבעה", "עשר", "בודקין", "את", "החמץ", "לאור", "הנר", "אלמא", "אור", "אורתא", "הוא"]

def words : List String := paragraph7 ++ paragraph8
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def line := words.map letters
def prayers := (line.zipIdx.filter fun p => p.1 == "ומתודה".toList).map Prod.snd

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hanina-b-gamliel» then decide ((words.drop 27).take 3 = ["חנינא", "בן", "גמליאל"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 52).take 2 = ["דבי", "שמואל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["אור", "של", "יום", "הכפורים"] ∧
     (words.drop 9).take 4 = ["שחרית", "מתפלל", "שבע", "ומתודה"] ∧
     (words.drop 17).take 4 = ["במנחה", "מתפלל", "שבע", "ומתודה"]) ∧
    (prayers.length = 4 ∧ prayers.map (fun i => line[i-1]?) = List.replicate 4 (some "שבע".toList) ∧ 7 * prayers.length = 28) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-hanina-b-gamliel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 43).take 6 = ["אלמא", "אור", "אורתא", "הוא", "שמע", "מינה"] ∧
     (words.drop 54).take 3 = ["לילי", "ארבעה", "עשר"] ∧
     (words.drop 43).take 4 = ["אלמא", "אור", "אורתא", "הוא"]) ∧
    (((List.range line.length).filter (fun i => (line.drop i).take 4 == ["אלמא","אור","אורתא","הוא"].map letters)).length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaninaAndTheFourConfessions
