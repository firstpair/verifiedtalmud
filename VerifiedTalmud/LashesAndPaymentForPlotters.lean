import VerifiedTalmud.Catalog
/-! 4a:11–12. The first flag marks Rabbi Meir’s view, the second a case where they pay. Rabbi Meir says the name that brings lashes brings payment; the Sages say whoever pays is not flogged. Rabbi Meir: eighty, for false testimony and for “as he plotted”; the Sages: forty. -/
namespace Talmud.LashesAndPaymentForPlotters
open Catalog

def paragraph11 : List String := ["מתני׳", "מעידין", "אנו", "באיש", "פלוני", "שחייב", "לחבירו", "מאתים", "זוז", "ונמצאו", "זוממין", "לוקין", "ומשלמין", "שלא", "השם", "המביאן", "לידי", "מכות", "מביאן", "לידי", "תשלומין", "דברי", "ר'", "מאיר", "וחכ\"א", "כל", "המשלם", "אינו", "לוקה"]
def paragraph12 : List String := ["מעידין", "אנו", "באיש", "פלוני", "שהוא", "חייב", "מלקות", "ארבעים", "ונמצאו", "זוממין", "לוקין", "שמונים", "משום", "(שמות", "כ,", "יג)", "לא", "תענה", "ברעך", "עד", "שקר", "ומשום", "(דברים", "יט,", "יט)", "ועשיתם", "לו", "כאשר", "זמם", "דברי", "ר'", "מאיר", "וחכ\"א", "אין", "לוקין", "אלא", "ארבעים:", "גמ׳"]

def words : List String := paragraph11 ++ paragraph12
abbrev lashes (followsMeir : Bool) : Nat := if followsMeir then 80 else 40
abbrev floggedAndPays (followsMeir pays : Bool) : Bool := followsMeir || !pays

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 21).take 3 = ["דברי", "ר'", "מאיר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 4 = ["כל", "המשלם", "אינו", "לוקה"]) ∧
    (floggedAndPays false p = !p ∧ floggedAndPays true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 37).take 4 = ["ונמצאו", "זוממין", "לוקין", "שמונים"]) ∧
    (lashes true = 80 ∧ lashes false = 40) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LashesAndPaymentForPlotters
