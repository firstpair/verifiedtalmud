import VerifiedTalmud.Catalog
/-! 42b:2–3. For a claim of one hundred, admitting fifty and denying fifty obligates an oath; denying all or admitting all does not. Rabba explains why the Torah singles out the partial admission. The first flag says he admitted all, the second that he is putting the creditor off until he has money. Not being brazen, he would admit all; his partial denial is a deferral, and the oath is imposed so that he admits all. -/
namespace Talmud.NoOneIsBrazenBeforeHisCreditor
open Catalog

def paragraph2 : List String := ["אלא", "בדרבה", "קמיפלגי", "דאמר", "רבה", "מפני", "מה", "אמרה", "תורה", "מודה", "מקצת", "הטענה", "ישבע", "חזקה", "אין", "אדם", "מעיז", "פניו", "בפני", "בעל", "חובו", "והאי", "בכולי'", "בעי", "דליכפריה", "והאי", "דלא", "כפריה", "משום", "דאינו", "מעיז", "פניו", "בפני", "בעל", "חובו"]
def paragraph3 : List String := ["ובכוליה", "בעי", "דלודי", "ליה", "והאי", "דלא", "אודי", "ליה", "אישתמוטי", "הוא", "דקא", "משתמיט", "מיניה", "סבר", "עד", "דהוי", "לי", "זוזי", "ופרענא", "ליה", "ורחמנא", "אמר", "רמי", "שבועה", "עילויה", "כי", "היכי", "דלודי", "ליה", "בכוליה"]

def words : List String := paragraph2 ++ paragraph3
abbrev partialAdmissionOath (admits denies : Nat) : Bool := decide (admits > 0 ∧ denies > 0)
abbrev oathNeeded (admitsAll deferring : Bool) := !admitsAll && deferring

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 3).take 4 = ["דאמר", "רבה", "מפני", "מה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 5).take 8 = ["מפני", "מה", "אמרה", "תורה", "מודה", "מקצת", "הטענה", "ישבע"]) ∧
    (partialAdmissionOath 50 50 = true ∧ partialAdmissionOath 0 100 = false ∧ partialAdmissionOath 100 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a d : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 43).take 5 = ["אישתמוטי", "הוא", "דקא", "משתמיט", "מיניה"]) ∧
    (oathNeeded a d = true ↔ a = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

end Talmud.NoOneIsBrazenBeforeHisCreditor
