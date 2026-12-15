import VerifiedTalmud.Catalog
/-! 115a:3. Rav Adda bar Mattana’s reformulation distinguishes the initial taking from later possession. Both stated protections survive return. The pair records protection from Sabbatical cancellation and from treatment as ordinary movable property of the heirs. It concerns only the effects attributed here to taking collateral. -/
namespace Talmud.CollateralReturnedButDebtProtected
open Catalog

def words : List String := ["אמר", "רב", "אדא", "בר", "מתנא", "ולאו", "תרוצי", "קא", "מתרצת", "לה", "תריץ", "הכי", "וכי", "מאחר", "שמחזירין", "למה", "ממשכנין", "מעיקרא", "שלא", "תהא", "שביעית", "משמטתו", "ולא", "יעשה", "מטלטלין", "אצל", "בניו"]

abbrev protections (taken : Bool) (_returned : Bool) := (taken,taken)

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-b-matna» then decide ((words.drop 1).take 4 = ["רב", "אדא", "בר", "מתנא"]) else
  false

theorem textualCase  :
    (inPassage «rav-adda-b-matna» = true ∧
     (words.drop 12).take 6 = ["וכי", "מאחר", "שמחזירין", "למה", "ממשכנין", "מעיקרא"]) ∧
    (protections true true = (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-adda-b-matna» = true ∧
     (words.drop 18).take 9 = ["שלא", "תהא", "שביעית", "משמטתו", "ולא", "יעשה", "מטלטלין", "אצל", "בניו"]) ∧
    (protections true r = protections true false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CollateralReturnedButDebtProtected
