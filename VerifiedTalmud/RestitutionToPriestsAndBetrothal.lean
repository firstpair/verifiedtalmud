import VerifiedTalmud.Catalog
/-! 44b:10. The first expression identifies restitution of property stolen from a convert. The aligned explanation specifies the death of the convert without heirs. The second expression denotes ownership by the priest. The cited example is using the property for betrothal. -/
namespace Talmud.RestitutionToPriestsAndBetrothal
open Catalog

def words : List String := ["אשר", "ישיבו", "זה", "גזל", "הגר", "לך", "הוא", "שלך", "יהיה", "אפילו", "לקדש", "בו", "את", "האשה"]

abbrev interpretation : List (String × String) := [("אשר ישיבו","restitution"),("לך","ownership")]

theorem textualCase  :
    ((words.drop 0).take 5 = ["אשר", "ישיבו", "זה", "גזל", "הגר"]) ∧
    (interpretation.head? = some ("אשר ישיבו","restitution")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 9 = ["לך", "הוא", "שלך", "יהיה", "אפילו", "לקדש", "בו", "את", "האשה"]) ∧
    (interpretation.getLast? = some ("לך","ownership") ∧ (words.reverse.take 4).reverse = ["לקדש","בו","את","האשה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RestitutionToPriestsAndBetrothal
