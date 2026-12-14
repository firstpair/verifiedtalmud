import VerifiedTalmud.Catalog
/-! 27b:8–9. The flags mark the woman herself and a witness treated like herself, such as her own maidservant in the Gemara’s first reading. The flag marks a case where her silence would permit the woman. Rav Ashi trusts her only where silence would forbid. -/
namespace Talmud.MaidservantSilenceTrusted
open Catalog

def paragraph8 : List String := ["ושפחה", "דידה", "לא", "מהימנא", "הא", "קתני", "אין", "אדם", "מעיד", "על", "עצמו", "הא", "שפחה", "דידה", "מהימנא", "שפחתה", "נמי", "כעצמה", "דמי"]
def paragraph9 : List String := ["רב", "אשי", "אמר", "הא", "והא", "בשפחה", "דידה", "ושפחה", "מיחזא", "חזיא", "ושתקה", "התם", "דשתיקתה", "מתירתה", "לא", "מהימנא", "הכא", "דשתיקתה", "אוסרתה", "מהימנא"]

def words : List String := paragraph8 ++ paragraph9
abbrev excluded (herself likeHerself : Bool) := herself || likeHerself
abbrev trusted (silencePermits : Bool) := !silencePermits

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 19).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 6).take 5 = ["אין", "אדם", "מעיד", "על", "עצמו"] ∧
     (words.drop 15).take 4 = ["שפחתה", "נמי", "כעצמה", "דמי"]) ∧
    (excluded false l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 31).take 4 = ["דשתיקתה", "מתירתה", "לא", "מהימנא"] ∧
     (words.drop 36).take 3 = ["דשתיקתה", "אוסרתה", "מהימנא"]) ∧
    (trusted p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.MaidservantSilenceTrusted
