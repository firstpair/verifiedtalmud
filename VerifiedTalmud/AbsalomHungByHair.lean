import VerifiedTalmud.Catalog
/-! 10b:14. Record the subject of the passage, named in the verse it cites. The school of Rabbi Yishmael adds what happened beneath him. David appears only in the verse. -/
namespace Talmud.AbsalomHungByHair
open Catalog

def words : List String := ["לפיכך", "נתלה", "בשערו", "שנאמר", "(שמואל", "ב", "יח,", "ט)", "ויקרא", "אבשלום", "לפני", "עבדי", "דוד", "ואבשלום", "רוכב", "על", "הפרד", "ויבא", "הפרד", "תחת", "שובך", "האלה", "הגדולה", "ויאחז", "ראשו", "באלה", "ויותן", "בין", "השמים", "ובין", "הארץ", "והפרד", "אשר", "תחתיו", "עבר", "[שקל", "ספסירא", "בעא", "למיפסקיה]", "תנא", "דבי", "רבי", "ישמעאל", "באותה", "שעה", "נבקע", "שאול", "מתחתיו"]

abbrev hung (p : Person) : Bool := decide (p = «absalom»)

def inPassage (p : Person) : Bool :=
  if p = «absalom» then decide ((words.drop 9).take 1 = ["אבשלום"]) else
  if p = «king-david» then decide ((words.drop 12).take 1 = ["דוד"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 42).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «absalom» = true ∧
     inPassage «king-david» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 3 = ["לפיכך", "נתלה", "בשערו"]) ∧
    (hung «absalom» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «absalom» = true ∧
     inPassage «king-david» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 43).take 5 = ["באותה", "שעה", "נבקע", "שאול", "מתחתיו"]) ∧
    (∀ p : Person, hung p = true → p = «absalom») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.AbsalomHungByHair
