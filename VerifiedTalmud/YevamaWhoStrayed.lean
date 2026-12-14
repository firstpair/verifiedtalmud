import VerifiedTalmud.Catalog
/-! 18b:6–9. The flags mark that she strayed and Rav Hamnuna’s view: a yevama who strayed is forbidden to the yavam. Rav Hamnuna is left unnamed, as the (I) and (II) entries are not settled. The halakha does not follow Rav Hamnuna; the mishna is Rabbi Akiva’s, who makes a woman forbidden by a prohibition like a forbidden relative. -/
namespace Talmud.YevamaWhoStrayed
open Catalog

def paragraph6 : List String := ["גמ׳", "אמר", "רב", "המנונא", "שומרת", "יבם", "שזינתה", "אסורה", "ליבמה", "ממאי", "מדקתני", "שומרת", "יבם", "וכנוסה"]
def paragraph7 : List String := ["אא\"ב", "אסירה", "משום", "הכי", "מתנה", "בהדה", "אלא", "א\"א", "לא", "אסירה", "היכי", "מתנה", "בהדה", "והתנן", "זה", "הכלל", "כל", "שאילו", "תיבעל", "ולא", "תהא", "אסורה", "לו", "לא", "היה", "מתנה", "עמה"]
def paragraph8 : List String := ["אמרי", "במערבא", "לית", "הילכתא", "כרב", "המנונא"]
def paragraph9 : List String := ["אלא", "הא", "דקתני", "שומרת", "יבם", "וכנוסה", "הא", "מני", "ר\"ע", "היא", "דאמר", "אין", "קידושין", "תופסין", "בחייבי", "לאוין", "ומשוי", "לה", "כי", "ערוה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev forbiddenToYavam (strayed hamnunaView : Bool) : Bool := strayed && hamnunaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 55).take 2 = ["ר\"ע", "היא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 5 = ["שומרת", "יבם", "שזינתה", "אסורה", "ליבמה"]) ∧
    (forbiddenToYavam true true = true ∧ forbiddenToYavam false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 41).take 4 = ["אמרי", "במערבא", "לית", "הילכתא"]) ∧
    (forbiddenToYavam s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.YevamaWhoStrayed
