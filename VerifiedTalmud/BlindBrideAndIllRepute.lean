import VerifiedTalmud.Catalog
/-! 36b:2–3. A true flag means she sees and so shows an injury to her mother. The model encodes only this distinction. A true flag marks a bad reputation from her youth. Other grounds for losing the fine are outside this model. -/
namespace Talmud.BlindBrideAndIllRepute
open Catalog

def paragraph2 : List String := ["סומכוס", "אומר", "משום", "ר\"מ", "סומא", "אין", "לה", "טענת", "בתולים:", "מ\"ט", "דסומכוס", "א\"ר", "זירא", "מפני", "שנחבטת", "על", "גבי", "קרקע", "כולהו", "נמי", "חבוטי", "מיחבטי", "כולהו", "רואות", "ומראות", "לאמן", "זו", "אינה", "רואה", "ואינה", "מראה", "לאמה:"]
def paragraph3 : List String := ["והיוצאת", "משום", "שם", "רע", "אין", "לה", "לא", "קנס", "ולא", "פיתוי:", "היוצאת", "משום", "שם", "רע", "בת", "סקילה", "היא", "אמר", "רב", "ששת", "הכי", "קאמר", "מי", "שיצא", "עליה", "שם", "רע", "בילדותה", "אין", "לה", "לא", "קנס", "ולא", "פיתוי"]

def words : List String := paragraph2 ++ paragraph3
abbrev shown (sees : Bool) := sees
abbrev fineDue (illRepute : Bool) := !illRepute

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 0).take 1 = ["סומכוס"]) else
  if p = «rav-zera» then decide ((words.drop 12).take 1 = ["זירא"]) else
  if p = «rav-sheshet» then decide ((words.drop 51).take 1 = ["ששת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 26).take 6 = ["זו", "אינה", "רואה", "ואינה", "מראה", "לאמה:"]) ∧
    (shown s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 54).take 12 = ["מי", "שיצא", "עליה", "שם", "רע", "בילדותה", "אין", "לה", "לא", "קנס", "ולא", "פיתוי"]) ∧
    (fineDue b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BlindBrideAndIllRepute
