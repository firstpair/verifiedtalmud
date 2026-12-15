import VerifiedTalmud.Catalog
/-! 13b:2–3. A permitting factor does not render another permitting factor piggul, so intent to burn the frankincense tomorrow makes the offering unfit without karet; the same holds for the two bowls of frankincense. The flags mark the intent and Rabbi Yosei’s view. Reish Lakish; anyone the model marks as reporting it is he. Rabbi Yosei is the Tanna Rabbi Yose ben Ḥalafta. -/
namespace Talmud.PermittingFactorDoesNotPigulAnother
open Catalog

def paragraph2 : List String := ["להקטיר", "לבונתה", "למחר", "רבי", "יוסי", "אומר", "פסול", "ואין", "בו", "כרת:", "אמר", "ר\"ל", "אומר", "היה", "ר'", "יוסי", "אין", "מתיר", "מפגל", "את", "המתיר"]
def paragraph3 : List String := ["וכן", "אתה", "אומר", "בשני", "בזיכי", "לבונה", "של", "לחם", "הפנים", "שאין", "מתיר", "מפגל", "את", "המתיר"]

def words : List String := paragraph2 ++ paragraph3
abbrev piggul (intentOnFrankincense yoseView : Bool) : Bool := intentOnFrankincense && !yoseView
abbrev reports (p : Person) : Bool := decide (p = «rabbi-shimon-b-lakish»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 2 = ["אמר", "ר\"ל"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 3 = ["יוסי", "אין", "מתיר"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 5 = ["אין", "מתיר", "מפגל", "את", "המתיר"]) ∧
    (piggul true true = false ∧ piggul true false = true ∧ piggul false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 4 = ["אמר", "ר\"ל", "אומר", "היה"]) ∧
    (∀ p : Person, reports p = true → p = «rabbi-shimon-b-lakish») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.PermittingFactorDoesNotPigulAnother
