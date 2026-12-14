import VerifiedTalmud.Catalog
/-! 6b:15–16. The first flag chooses rejoicing over appearance as the criterion. Rabbi Zeira’s question assumes she is obligated in rejoicing and not in appearance. Read that view as placing no obligation of rejoicing on the woman herself. His reply to Rabbi Zeira was given on Rabbi Zeira’s terms. -/
namespace Talmud.WomanAndDelay
open Catalog

def paragraph15 : List String := ["בעי", "ר'", "זירא", "אשה", "מה", "היא", "בבל", "תאחר", "מי", "אמרינן", "הא", "לא", "מיחייבא", "בראיה", "או", "דלמא", "הא", "איתה", "בשמחה"]
def paragraph16 : List String := ["א\"ל", "אביי", "ותיפוק", "ליה", "דהא", "איתה", "בשמחה", "ומי", "אמר", "אביי", "הכי", "והאמר", "אביי", "אשה", "בעלה", "משמחה", "לדבריו", "דר'", "זירא", "קאמר"]

def words : List String := paragraph15 ++ paragraph16
abbrev subjectTo (byRejoicing inAppearance inRejoicing : Bool) := if byRejoicing then inRejoicing else inAppearance

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["זירא", "אשה"]) else
  if p = «abaye» then decide ((words.drop 20).take 2 = ["אביי", "ותיפוק"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 9 = ["הא", "לא", "מיחייבא", "בראיה", "או", "דלמא", "הא", "איתה", "בשמחה"]) ∧
    (subjectTo c false true = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 30).take 5 = ["והאמר", "אביי", "אשה", "בעלה", "משמחה"]) ∧
    (subjectTo c false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WomanAndDelay
