import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42b:2–3. In Abba’s question to Rav Yehuda keep Zakkai as the name attached to the setting. Shmuel’s two reports have opposite outcomes. Test the two assignments to the whole field and half the field without choosing one. Under this pair of interpretations observing the outcome of either one fixed case uniquely determines the assignment to both cases. -/
namespace Talmud.TheQuestionAtRavZakkaisHouse
open Catalog

def paragraph2 : List String := ["רמי", "ליה", "רבי", "אבא", "לרב", "יהודה", "במערתא", "דבי", "רב", "זכאי", "מי", "אמר", "שמואל", "שותף", "יש", "לו", "חזקה", "והאמר", "שמואל", "שותף", "כיורד", "ברשות", "דמי", "לאו", "למימרא", "דשותף", "אין", "לו", "חזקה", "לא", "קשיא", "הא", "דנחית", "לכולה", "הא", "דנחית", "לפלגא"]
def paragraph3 : List String := ["אמרי", "לה", "להאי", "גיסא", "ואמרי", "לה", "להאי", "גיסא"]
def words : List String := paragraph2 ++ paragraph3

def presumption (wholeWins whole : Bool) := decide (wholeWins = whole)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 2).take 2 = ["רבי", "אבא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 4).take 2 = ["לרב", "יהודה"]) else
  if p = «rav-zakkai-house-bava-batra» then decide ((words.drop 7).take 3 = ["דבי", "רב", "זכאי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 3 = ["מי", "אמר", "שמואל"]) else
  false

theorem twoAssignments (d w : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-zakkai-house-bava-batra» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 0).take 13 = ["רמי", "ליה", "רבי", "אבא", "לרב", "יהודה", "במערתא", "דבי", "רב", "זכאי", "מי", "אמר", "שמואל"] ∧
     (words.drop 31).take 6 = ["הא", "דנחית", "לכולה", "הא", "דנחית", "לפלגא"] ∧
     (words.drop 37).take 8 = ["אמרי", "לה", "להאי", "גיסא", "ואמרי", "לה", "להאי", "גיסא"]) ∧
    (presumption d true ≠ presumption d false ∧ presumption true w ≠ presumption false w) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases w <;> decide

theorem oneCaseFixesBoth (d e w : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 4 = ["שותף", "יש", "לו", "חזקה"] ∧
     (words.drop 25).take 4 = ["דשותף", "אין", "לו", "חזקה"] ∧
     (words.drop 37).take 8 = ["אמרי", "לה", "להאי", "גיסא", "ואמרי", "לה", "להאי", "גיסא"]) ∧
    (presumption d w = presumption e w ↔ d = e) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> cases w <;> decide

end Talmud.TheQuestionAtRavZakkaisHouse
