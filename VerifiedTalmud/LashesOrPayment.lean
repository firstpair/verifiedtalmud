import VerifiedTalmud.Catalog
/-! 71a:2. Theft and slaughter on Yom Kippur. Not both lashes and payment. -/
namespace Talmud.LashesOrPayment
open Catalog

def words : List String := ["גנב", "וטבח", "ביום", "הכפורים", "וכו':", "אמרי", "אמאי", "נהי", "דקטלא", "ליכא", "מלקות", "מיהא", "איכא", "וקי\"ל", "דאינו", "לוקה", "ומשלם"]

abbrev both3576 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 5 = ["גנב", "וטבח", "ביום", "הכפורים", "וכו':"]) ∧
    (both3576 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["וקי\"ל", "דאינו", "לוקה", "ומשלם"]) ∧
    (both3576 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LashesOrPayment
