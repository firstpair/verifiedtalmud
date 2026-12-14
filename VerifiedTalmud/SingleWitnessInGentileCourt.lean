import VerifiedTalmud.Catalog
/-! 114a:1–2. The flags mark a single witness and a court that extracts money on his word alone. The flag marks that they rely on him as on two witnesses. The question is left unresolved. -/
namespace Talmud.SingleWitnessInGentileCourt
open Catalog

def paragraph1 : List String := ["אפומא", "דחד", "ולא", "אמרן", "אלא", "חד", "אבל", "בתרי", "לא", "וחד", "נמי", "לא", "אמרן", "אלא", "בדיני", "דמגיסתא", "אבל", "בי", "דוואר", "אינהו", "נמי", "חד", "אמומתא", "שדו", "ליה"]
def paragraph2 : List String := ["אמר", "רב", "אשי", "כי", "הוינא", "בי", "רב", "הונא", "איבעיא", "לן", "אדם", "חשוב", "דסמכי", "עליה", "כבי", "תרי", "מפקי", "ממונא", "אפומיה", "ולא", "איבעי", "ליה", "לאסהודי", "או", "דלמא", "כיון", "דאדם", "חשוב", "הוא", "לא", "מצי", "משתמיט", "להו", "ומצי", "לאסהודי", "תיקו"]

def words : List String := paragraph1 ++ paragraph2
abbrev banned (single forcefulCourt : Bool) := single && forcefulCourt
abbrev likeTwo (important : Bool) := important

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 25).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (s c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 2).take 7 = ["ולא", "אמרן", "אלא", "חד", "אבל", "בתרי", "לא"]) ∧
    (banned s c = true ↔ s = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases c <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 35).take 6 = ["אדם", "חשוב", "דסמכי", "עליה", "כבי", "תרי"]) ∧
    (likeTwo i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SingleWitnessInGentileCourt
