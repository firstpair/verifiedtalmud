import VerifiedTalmud.Catalog
/-! 82a:6. Fix the stated sufficient majority. In the explanation for Reish Lakish by Rav Shesha son of Rav Idi, liquid impurity is rabbinic. Changing to creeping-animal impurity already changes the result. Within these three examples, failure of nullification need not involve impurity. The pure example matches the result for the more stringent impurity source. -/
namespace Talmud.HoldingPurityFixedInTheMixture
open Catalog

def words : List String := ["אדתני", "סיפא", "אבל", "חתיכה", "של", "חטאת", "טהורה", "שנתערבה", "במאה", "חתיכות", "של", "חולין", "טהורות", "לא", "תעלה", "ניפלוג", "וליתני", "בדידה", "במה", "דברים", "אמורים", "בטומאת", "משקין", "אבל", "בטומאת", "שרץ", "לא", "טהורה", "בטהורות", "עדיף", "ליה"]
def context82ap4 : List String := ["ולר\"ל", "מאי", "שנא", "רישא", "ומ\"ש", "סיפא", "א\"ר", "שישא", "בריה", "דרב", "אידי", "רישא", "בטומאת", "משקין", "דרבנן", "סיפא", "דאורייתא"]
def context82ap5 : List String := ["אבל", "טומאת", "שרץ", "מאי", "לא", "תעלה"]


inductive Source where
  | liquid | creeping | pure
  deriving DecidableEq
def nullified (kind : Source) := decide (kind = .liquid)

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((context82ap4.drop 7).take 4 = ["שישא", "בריה", "דרב", "אידי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((context82ap4.drop 0).take 1 = ["ולר\"ל"]) else
  false

theorem parallelCase :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (context82ap5.drop 0).take 6 = ["אבל", "טומאת", "שרץ", "מאי", "לא", "תעלה"] ∧
     (words.drop 18).take 9 = ["במה", "דברים", "אמורים", "בטומאת", "משקין", "אבל", "בטומאת", "שרץ", "לא"]) ∧
    (nullified .liquid = true ∧ nullified .creeping = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem strongerIllustration (s : Source) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 3).take 10 = ["חתיכה", "של", "חטאת", "טהורה", "שנתערבה", "במאה", "חתיכות", "של", "חולין", "טהורות"] ∧
     (words.drop 27).take 4 = ["טהורה", "בטהורות", "עדיף", "ליה"]) ∧
    (nullified s = false ↔ s = .pure ∨ s = .creeping) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.HoldingPurityFixedInTheMixture
