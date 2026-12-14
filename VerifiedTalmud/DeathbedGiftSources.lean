import VerifiedTalmud.Catalog
/-! 147a:4–5. Record the chain stated for the verse about a daughter. Record the chain stated for the verse about brothers. -/
namespace Talmud.DeathbedGiftSources
open Catalog

def paragraph4 : List String := ["א\"ר", "זירא", "אמר", "רב", "מנין", "למתנת", "שכיב", "מרע", "שהיא", "מן", "התורה", "שנאמר", "(במדבר", "כז,", "ח)", "והעברתם", "את", "נחלתו", "לבתו", "יש", "לך", "העברה", "אחרת", "שהיא", "כזו", "ואי", "זו", "זו", "מתנת", "שכיב", "מרע"]
def paragraph5 : List String := ["רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "מהכא", "(במדבר", "כז,", "ט)", "ונתתם", "את", "נחלתו", "לאחיו", "יש", "לך", "נתינה", "אחרת", "שהיא", "כזו", "ואי", "זו", "זו", "מתנת", "שכיב", "מרע"]

def words : List String := paragraph4 ++ paragraph5
abbrev tradent (p : Person) : Option Person := if p = «rav-zera» then some «rav» else if p = «rav-nachman-b-yaakov» then some «rabbah-b-avuha» else none

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 1 = ["זירא"]) else
  if p = «rav» then decide ((words.drop 2).take 3 = ["אמר", "רב", "מנין"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 32).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 34).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 15).take 4 = ["והעברתם", "את", "נחלתו", "לבתו"] ∧
     (words.drop 19).take 6 = ["יש", "לך", "העברה", "אחרת", "שהיא", "כזו"]) ∧
    (tradent «rav-zera» = some «rav») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 41).take 4 = ["ונתתם", "את", "נחלתו", "לאחיו"] ∧
     (words.drop 45).take 6 = ["יש", "לך", "נתינה", "אחרת", "שהיא", "כזו"]) ∧
    (tradent «rav-nachman-b-yaakov» = some «rabbah-b-avuha» ∧ tradent «rav-nachman-b-yaakov» ≠ tradent «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeathbedGiftSources
