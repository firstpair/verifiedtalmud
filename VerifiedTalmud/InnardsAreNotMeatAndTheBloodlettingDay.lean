import VerifiedTalmud.Catalog
/-! 20b:5–7. The flags mark his view, innards, fish, and a day of bloodletting. For him innards are not meat. He is taken to be the second Rabban Shimon ben Gamliel, as in other baraitot of his generation. The flags are as before. On a day of bloodletting one does not eat fish, so an agent would never bring fish instead of meat. -/
namespace Talmud.InnardsAreNotMeatAndTheBloodlettingDay
open Catalog

def paragraph5 : List String := ["וכן", "היה", "רשב\"ג", "אומר", "קרביים", "לאו", "בשר", "הן", "ואוכליהן", "לאו", "בר", "איניש"]
def paragraph6 : List String := ["ולת\"ק", "מ\"ש", "בבשר", "עופות", "משום", "דרגיל", "איניש", "דאמר", "לא", "אשכחי", "בשרא", "דחיותא", "ואתאי", "בשרא", "דציפרא", "אי", "הכי", "הכי", "נמי", "עביד", "איניש", "למימרא", "לא", "אשכחי", "בשרא", "דחיותא", "ואתאי", "דגים"]
def paragraph7 : List String := ["אמר", "רב", "פפא", "ביום", "הקזה", "עסקינן", "דלא", "אכיל", "איניש", "דגים"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev countsAsMeat (simeon innards fish bloodletting : Bool) : Bool := (innards && !simeon) || (fish && !bloodletting)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 2).take 1 = ["רשב\"ג"]) else
  if p = «rav-pappa» then decide ((words.drop 41).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 4).take 4 = ["קרביים", "לאו", "בשר", "הן"]) ∧
    (countsAsMeat true true false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 43).take 7 = ["ביום", "הקזה", "עסקינן", "דלא", "אכיל", "איניש", "דגים"]) ∧
    (countsAsMeat s false true true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.InnardsAreNotMeatAndTheBloodlettingDay
