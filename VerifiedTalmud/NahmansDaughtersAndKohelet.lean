import VerifiedTalmud.Catalog
/-! 45a:18. The flags mark that they stirred a boiling pot unharmed and that this was by merit. If it was merit, they would refute “a woman among all these I have not found”. They were taken captive, and Rav Ilish with them; their immunity was not merit, so the verse stands. -/
namespace Talmud.NahmansDaughtersAndKohelet
open Catalog

def words : List String := ["בנתיה", "דרב", "נחמן", "בחשן", "קדרא", "בידייהו", "קשיא", "ליה", "לרב", "עיליש", "כתיב", "(קהלת", "ז,", "כח)", "אדם", "אחד", "מאלף", "מצאתי", "ואשה", "בכל", "אלה", "לא", "מצאתי", "הא", "איכא", "בנתיה", "דרב", "נחמן", "גרמא", "להו", "מילתא", "ואשתביין", "ואישתבאי", "איהו", "נמי", "בהדייהו"]

abbrev refutesVerse (unharmed byMerit : Bool) : Bool := unharmed && byMerit

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 1).take 2 = ["דרב", "נחמן"]) else
  if p = «rav-ilish» then decide ((words.drop 8).take 2 = ["לרב", "עיליש"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ilish» = true ∧
     (words.drop 23).take 5 = ["הא", "איכא", "בנתיה", "דרב", "נחמן"]) ∧
    (refutesVerse true m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (u : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-ilish» = true ∧
     (words.drop 28).take 4 = ["גרמא", "להו", "מילתא", "ואשתביין"]) ∧
    (refutesVerse u false = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.NahmansDaughtersAndKohelet
