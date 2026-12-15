import VerifiedTalmud.Catalog
/-! 81a:8–9. Phrase 0 is “do not eat”, which would imply the olive-bulk measure, phrase 1 “do not be afflicted”, which means “get up and eat”; phrase 2 is Rav Hoshaya’s proposal. Reish Lakish explains that neither of the first two fits. “Beware” and “lest” each count as a negative commandment, so the proposed wording would multiply the prohibitions to three. -/
namespace Talmud.WhyNoWarningForAffliction
open Catalog

def paragraph8 : List String := ["גמ׳", "אמר", "ר\"ל", "מפני", "מה", "לא", "נאמרה", "אזהרה", "בעינוי", "משום", "דלא", "אפשר", "היכי", "נכתוב", "נכתוב", "רחמנא", "לא", "יאכל", "אכילה", "בכזית", "נכתוב", "רחמנא", "לא", "תעונה", "קום", "אכול", "משמע"]
def paragraph9 : List String := ["מתקיף", "לה", "רב", "הושעיא", "נכתוב", "רחמנא", "השמר", "פן", "לא", "תעונה", "א\"כ", "נפישי", "להו", "לאוי"]

def words : List String := paragraph8 ++ paragraph9
abbrev fitsAffliction (phrase : Nat) : Bool := phrase == 2
abbrev negatives (beware lest : Bool) : Nat := 1 + (if beware then 1 else 0) + (if lest then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 2).take 1 = ["ר\"ל"]) else
  if p = «rav-hoshaya» then decide ((words.drop 29).take 2 = ["רב", "הושעיא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 20).take 7 = ["נכתוב", "רחמנא", "לא", "תעונה", "קום", "אכול", "משמע"]) ∧
    (fitsAffliction 0 = false ∧ fitsAffliction 1 = false ∧ fitsAffliction 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-hoshaya» = true ∧
     (words.drop 31).take 10 = ["נכתוב", "רחמנא", "השמר", "פן", "לא", "תעונה", "א\"כ", "נפישי", "להו", "לאוי"]) ∧
    (negatives true true = 3 ∧ negatives false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyNoWarningForAffliction
