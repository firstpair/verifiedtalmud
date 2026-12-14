import VerifiedTalmud.Catalog
/-! 110b:2–4. The flags mark one who is particular about pairs and drinking in pairs. Whoever is particular is harmed; whoever is not, is not. The number counts cups and the flag marks a danger from sorcery rather than from demons. Rav Dimi’s two eggs are dangerous; four, six, eight and ten are not, except for sorcery. -/
namespace Talmud.PairsForDemonsAndForSorcery
open Catalog

def paragraph2 : List String := ["במערבא", "לא", "קפדי", "אזוגי", "רב", "דימי", "מנהרדעא", "קפיד", "אפילו", "ארושמא", "דחביתא", "הוה", "עובדא", "ופקע", "חביתא", "כללא", "דמילתא", "כל", "דקפיד", "קפדי", "בהדיה", "ודלא", "קפיד", "לא", "קפדי", "בהדיה", "ומיהו", "למיחש", "מיבעי"]
def paragraph3 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "שתי", "ביצים", "ושתי", "אגוזין", "שתי", "קישואין", "ודבר", "אחר", "הלכה", "למשה", "מסיני", "ומסתפקא", "להו", "לרבנן", "מאי", "ניהו", "דבר", "אחר", "וגזור", "רבנן", "בכולהו", "זוגי", "משום", "דבר", "אחר"]
def paragraph4 : List String := ["והא", "דאמרן", "עשרה", "תמניא", "שיתא", "ארבעה", "אין", "בהן", "משום", "זוגי", "לא", "אמרן", "אלא", "לענין", "מזיקין", "אבל", "לענין", "כשפים", "אפילו", "טובא", "נמי", "חיישינן"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev harmed (particular inPairs : Bool) := particular && inPairs
abbrev dangerous (count : Nat) (sorcery : Bool) : Bool := count % 2 == 0 && (sorcery || count < 4)

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi-of-nehardea» then decide ((words.drop 4).take 3 = ["רב", "דימי", "מנהרדעא"]) else
  if p = «rav-dimi» then decide ((words.drop 29).take 4 = ["כי", "אתא", "רב", "דימי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-dimi-of-nehardea» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 17).take 4 = ["כל", "דקפיד", "קפדי", "בהדיה"]) ∧
    (harmed true true = true ∧ harmed false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rav-dimi-of-nehardea» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 61).take 8 = ["עשרה", "תמניא", "שיתא", "ארבעה", "אין", "בהן", "משום", "זוגי"]) ∧
    (dangerous 2 false = true ∧ dangerous 4 false = false ∧ dangerous 4 true = true ∧ dangerous 3 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PairsForDemonsAndForSorcery
