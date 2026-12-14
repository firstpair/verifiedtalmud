import VerifiedTalmud.Catalog
/-! 29b:1–2. The flags record bringing a non-sacred animal into the courtyard and eating a carcass of a bird killed by pinching. The male involves one uncertain prohibition, the female two. The two are the carcass and the non-sacred animal in the courtyard. Rav Aḥa son of Rav Ika objects that perhaps they only appear as two by rabbinic law; the definition counts at least the carcass in any case. -/
namespace Talmud.MaleAndFemaleBirdUncertainProhibitions
open Catalog

def paragraph1 : List String := ["לא", "אם", "אמרת", "בזכר", "שכן", "איסור", "אחד", "תאמר", "בנקבה", "ששני", "איסורין"]
def paragraph2 : List String := ["מאי", "שני", "איסורין", "לאו", "איסור", "נבילה", "וחולין", "בעזרה", "מתקיף", "לה", "רב", "אחא", "בריה", "דרב", "איקא", "ודילמא", "מיחייב", "עליה", "משום", "דמיתחזי", "כתרין", "איסורין", "מדרבנן"]

def words : List String := paragraph1 ++ paragraph2
abbrev prohibitions (nonSacredInCourt carcass : Bool) : Nat := (if nonSacredInCourt then 1 else 0) + (if carcass then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 21).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 0).take 7 = ["לא", "אם", "אמרת", "בזכר", "שכן", "איסור", "אחד"]) ∧
    (prohibitions true false = 1 ∧ prohibitions true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     (words.drop 15).take 4 = ["איסור", "נבילה", "וחולין", "בעזרה"]) ∧
    (prohibitions c true ≥ 1) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MaleAndFemaleBirdUncertainProhibitions
