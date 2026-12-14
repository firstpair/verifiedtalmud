import VerifiedTalmud.Catalog
/-! 22a:1–2. Number the readings in order: blackening one’s face over words of Torah, and being hard toward one’s household. Plain Rabba is taken as Rabba bar Naḥmani. Rav Adda bar Matna answers his wife about the children as he leaves for the study hall. -/
namespace Talmud.BlackAsARaven
open Catalog

def paragraph1 : List String := ["שמשכים", "ומעריב", "עליהן", "לבית", "המדרש", "רבה", "אמר", "במי", "שמשחיר", "פניו", "עליהן", "כעורב"]
def paragraph2 : List String := ["רבא", "אמר", "במי", "שמשים", "עצמו", "אכזרי", "על", "בניו", "ועל", "בני", "ביתו", "כעורב", "כי", "הא", "דרב", "אדא", "בר", "מתנא", "הוה", "קאזיל", "לבי", "רב", "אמרה", "ליה", "דביתהו", "ינוקי", "דידך", "מאי", "אעביד", "להו", "אמר", "לה", "מי", "שלימו", "קורמי", "באגמא"]

def words : List String := paragraph1 ++ paragraph2
abbrev readingOf (p : Person) : Option Nat := if p = «rabbah-b-nachmani» then some 1 else if p = «rava» then some 2 else none
abbrev exampleFor (n : Nat) : Option Person := if n = 2 then some «rav-adda-b-matna» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 5).take 2 = ["רבה", "אמר"]) else
  if p = «rava» then decide ((words.drop 12).take 2 = ["רבא", "אמר"]) else
  if p = «rav-adda-b-matna» then decide ((words.drop 27).take 3 = ["אדא", "בר", "מתנא"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     (words.drop 7).take 5 = ["במי", "שמשחיר", "פניו", "עליהן", "כעורב"] ∧
     (words.drop 14).take 4 = ["במי", "שמשים", "עצמו", "אכזרי"]) ∧
    (readingOf «rabbah-b-nachmani» = some 1 ∧ readingOf «rava» = some 2 ∧ readingOf «rabbah-b-nachmani» ≠ readingOf «rava») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     (words.drop 44).take 4 = ["מי", "שלימו", "קורמי", "באגמא"]) ∧
    (exampleFor 2 = some «rav-adda-b-matna») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlackAsARaven
