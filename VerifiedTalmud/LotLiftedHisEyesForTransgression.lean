import VerifiedTalmud.Catalog
/-! 23a:15–16. No: every phrase of the verse speaks of transgression, matching the language of lust elsewhere; the second flag marks that language. “And Lot lifted up his eyes” parallels “his master’s wife lifted her eyes”; the second flag marks that parallel. -/
namespace Talmud.LotLiftedHisEyesForTransgression
open Catalog

def paragraph15 : List String := ["ודלמא", "הוא", "נמי", "לשום", "מצוה", "איכווין", "אמר", "רבי", "יוחנן", "כל", "הפסוק", "הזה", "על", "שם", "עבירה", "נאמר"]
def paragraph16 : List String := ["(בראשית", "יג,", "י)", "וישא", "לוט", "(בראשית", "לט,", "ז)", "ותשא", "אשת", "אדוניו", "את", "עיניה", "[את", "עיניו]", "(שופטים", "יד,", "ג)", "כי", "היא", "ישרה", "בעיני"]

def words : List String := paragraph15 ++ paragraph16
abbrev forMitzva (intent lustfulPhrase : Bool) := intent && !lustfulPhrase

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 4 = ["אמר", "רבי", "יוחנן", "כל"]) else
  if p = «lot» then decide ((words.drop 19).take 2 = ["וישא", "לוט"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «lot» = true ∧
     (words.drop 9).take 7 = ["כל", "הפסוק", "הזה", "על", "שם", "עבירה", "נאמר"]) ∧
    (forMitzva i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «lot» = true ∧
     (words.drop 19).take 2 = ["וישא", "לוט"]) ∧
    (forMitzva true l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LotLiftedHisEyesForTransgression
