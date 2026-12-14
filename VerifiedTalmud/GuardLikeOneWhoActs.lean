import VerifiedTalmud.Catalog
/-! 93a:10–11. Rav Aḥa bar Rav Huna objects from the guard of the heifer. Rabba bar Ulla, linked to the catalog entry spelled Rava bar Ulla, answers that it is a decree lest he move a limb. He eats from each field in proportion and not from one alone. Rav Kahana has namesakes and is not modeled. -/
namespace Talmud.GuardLikeOneWhoActs
open Catalog

def paragraph10 : List String := ["מתיב", "רב", "אחא", "בר", "רב", "הונא", "המשמר", "את", "הפרה", "מטמא", "בגדים", "ואי", "אמרת", "משמר", "לאו", "כעושה", "מעשה", "דמי", "אמאי", "מטמא", "בגדים", "אמר", "רבה", "בר", "עולא", "גזירה", "שמא", "יזיז", "בה", "אבר"]
def paragraph11 : List String := ["מתיב", "רב", "כהנא", "המשמר", "ארבע", "וחמש", "מקשאות", "הרי", "זה", "לא", "ימלא", "כריסו", "מאחד", "מהן", "אלא", "מכל", "אחד", "ואחד", "אוכל", "לפי", "חשבון", "ואי", "אמרת", "משמר", "לאו", "כעושה", "מעשה", "דמי", "אמאי", "אוכל"]

def words : List String := paragraph10 ++ paragraph11
abbrev defilesGarments (guardLikeDoer decree : Bool) := guardLikeDoer || decree
abbrev mayEat (guardLikeDoer fromOneOnly : Bool) := guardLikeDoer && !fromOneOnly

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 1).take 5 = ["רב", "אחא", "בר", "רב", "הונא"]) else
  if p = «rava-bar-ulla» then decide ((words.drop 22).take 3 = ["רבה", "בר", "עולא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rava-bar-ulla» = true ∧
     (words.drop 25).take 5 = ["גזירה", "שמא", "יזיז", "בה", "אבר"]) ∧
    (defilesGarments false d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (o : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rava-bar-ulla» = true ∧
     (words.drop 39).take 12 = ["לא", "ימלא", "כריסו", "מאחד", "מהן", "אלא", "מכל", "אחד", "ואחד", "אוכל", "לפי", "חשבון"]) ∧
    (mayEat true o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.GuardLikeOneWhoActs
