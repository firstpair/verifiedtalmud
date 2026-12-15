import VerifiedTalmud.Catalog
/-! 16b:1–4. The first flag marks one warned against serving, the second one who may eat sacrificial meat. A blemished priest may eat and still desecrates; a mourner, who may not eat, all the more so. The flags are as before. The blemished priest and the non-priest are both warned and desecrate if they serve, and the mourner is warned too. -/
namespace Talmud.BlemishedPriestAndNonPriestProve
open Catalog

def paragraph1 : List String := ["בעל", "מום", "שאוכל", "אם", "עבד", "חילל", "אונן", "שאין", "אוכל", "אינו", "דין", "שאם", "עבד", "חילל"]
def paragraph2 : List String := ["מה", "לבעל", "מום", "שכן", "עשה", "בו", "קרבין", "כמקריבין"]
def paragraph3 : List String := ["זר", "יוכיח", "מה", "לזר", "שכן", "אין", "לו", "תקנה"]
def paragraph4 : List String := ["בעל", "מום", "יוכיח", "וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שהן", "מוזהרין", "ואם", "עבדו", "חיללו", "אף", "אני", "אביא", "אונן", "שמוזהר", "ואם", "עבד", "חילל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev desecrates (warned : Bool) (eats : Bool) : Bool := warned || !eats

theorem textualCase (w : Bool) :
    ((words.drop 6).take 8 = ["אונן", "שאין", "אוכל", "אינו", "דין", "שאם", "עבד", "חילל"]) ∧
    (desecrates w false = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (e : Bool) :
    ((words.drop 45).take 8 = ["הצד", "השוה", "שבהן", "שהן", "מוזהרין", "ואם", "עבדו", "חיללו"]) ∧
    (desecrates true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.BlemishedPriestAndNonPriestProve
