import VerifiedTalmud.Catalog
/-! 20b:22–25. The first flag marks a bill found among torn documents, the second a note that it was paid. Rav Safra explains that the bill was found among torn documents, so it is treated as paid. Rav Safra again speaks of torn documents. A bill neither torn nor marked paid is not treated as paid. -/
namespace Talmud.BillFoundAmongTornDocuments
open Catalog

def paragraph22 : List String := ["ת\"ש", "נמצא", "לאחד", "בין", "שטרותיו", "שטרו", "של", "יוסף", "בן", "שמעון", "פרוע", "שטרות", "שניהם", "פרועין"]
def paragraph23 : List String := ["כדאמר", "רב", "ספרא", "שנמצא", "בין", "שטרות", "קרועין", "הכא", "נמי", "שנמצא", "בין", "שטרות", "קרועין"]
def paragraph24 : List String := ["ת\"ש", "שבועה", "שלא", "פקדנו", "אבא", "ושלא", "אמר", "לנו", "אבא", "ושלא", "מצאנו", "בין", "שטרותיו", "של", "אבא", "ששטר", "זה", "פרוע"]
def paragraph25 : List String := ["אמר", "רב", "ספרא", "שנמצא", "בין", "שטרות", "קרועין"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24 ++ paragraph25
abbrev treatedAsPaid (amongTornDocuments markedPaid : Bool) := amongTornDocuments || markedPaid

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 14).take 3 = ["כדאמר", "רב", "ספרא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 21).take 4 = ["הכא", "נמי", "שנמצא", "בין"]) ∧
    (treatedAsPaid true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 45).take 4 = ["אמר", "רב", "ספרא", "שנמצא"]) ∧
    (treatedAsPaid false false = false ∧ treatedAsPaid a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BillFoundAmongTornDocuments
