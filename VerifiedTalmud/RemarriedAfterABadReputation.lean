import VerifiedTalmud.Catalog
/-! 25a:4–5. First flag: the man divorced his wife for her bad reputation or vow; second: he remarried her anyway. The question is whether he must divorce her. The Hebrew writes רבה בר הונא, taken as rabbah-b-rav-huna as the English reads. First flag: the man is suspected with a married woman; second: he married her after her divorce. Even if he married her, he must divorce her. -/
namespace Talmud.RemarriedAfterABadReputation
open Catalog

def paragraph4 : List String := ["תנן", "התם", "המוציא", "את", "אשתו", "משום", "שם", "רע", "לא", "יחזיר", "משום", "נדר", "לא", "יחזיר", "שלח", "ליה", "רבה", "בר", "הונא", "לרבה", "בר", "ר\"נ", "ילמדנו", "רבינו", "כנס", "מהו", "שיוציא"]
def paragraph5 : List String := ["א\"ל", "תנינא", "הנטען", "על", "אשת", "איש", "והוציאה", "מתחת", "ידו", "אע\"פ", "שכנס", "יוציא", "א\"ל", "מי", "דמי", "התם", "הוציאוה", "והכא", "הוציאה", "ורבה", "בר", "ר\"נ", "מתניתין", "נמי", "הוציאה", "תנן"]

def words : List String := paragraph4 ++ paragraph5
abbrev askedCase (divorcedForRumor remarried : Bool) : Bool := divorcedForRumor && remarried
abbrev suspectMustDivorce (suspected married : Bool) : Bool := suspected && married

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 16).take 3 = ["רבה", "בר", "הונא"]) else
  false

theorem textualCase (d r : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 22).take 5 = ["ילמדנו", "רבינו", "כנס", "מהו", "שיוציא"]) ∧
    (askedCase true true = true ∧ askedCase d false = false ∧ askedCase false r = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence (s m : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     (words.drop 29).take 7 = ["הנטען", "על", "אשת", "איש", "והוציאה", "מתחת", "ידו"]) ∧
    (suspectMustDivorce true true = true ∧ suspectMustDivorce false m = false ∧ suspectMustDivorce s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases m <;> decide

end Talmud.RemarriedAfterABadReputation
