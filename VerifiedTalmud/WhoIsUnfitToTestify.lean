import VerifiedTalmud.Catalog
/-! 74a:2–3. The third flag selects Rav Pappa’s explanation. The dice player is fit by Torah law and disqualified by the Rabbis. -/
namespace Talmud.WhoIsUnfitToTestify
open Catalog

def paragraph2 : List String := ["וכי", "תימא", "כיון", "דאית", "ליה", "היתר", "מן", "התורה", "קא", "חייל", "קרבן", "שבועה", "והתנן", "שבועת", "העדות", "אינה", "נוהגת", "אלא", "בראויין", "להעיד", "והוינן", "בה", "למעוטי", "מאי", "רב", "פפא", "אמר", "למעוטי", "מלך"]
def paragraph3 : List String := ["רב", "אחא", "בר", "יעקב", "אמר", "למעוטי", "משחק", "בקוביא", "והא", "משחק", "בקוביא", "מדאורייתא", "מיחזי", "חזי", "ורבנן", "הוא", "דפסלוהו", "ולא", "קא", "חיילא", "עליה", "שבועה"]

def words : List String := paragraph2 ++ paragraph3
abbrev excluded (king gambler likePappa : Bool) := if likePappa then king else gambler

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 24).take 3 = ["רב", "פפא", "אמר"]) else
  if p = «rav-aha-b-yaakov» then decide ((words.drop 29).take 5 = ["רב", "אחא", "בר", "יעקב", "אמר"]) else
  false

theorem textualCase (k g : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 27).take 2 = ["למעוטי", "מלך"]) ∧
    (excluded k g true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases g <;> decide

theorem consequence (k g : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 34).take 3 = ["למעוטי", "משחק", "בקוביא"]) ∧
    (excluded k g false = g) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases g <;> decide

end Talmud.WhoIsUnfitToTestify
