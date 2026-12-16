import VerifiedTalmud.Catalog
/-! 20a:13–14. In an unspecified dedication the sale instructions are parallel. Male animals are sold for burnt offerings and females for peace offerings. The two inputs are proceeds in a common unit. Both join the rest of the property for Temple maintenance. -/
namespace Talmud.TwoSalesOneMaintenanceFund
open Catalog

def paragraph13 : List String := ["תנן", "התם", "המקדיש", "נכסיו", "והיה", "בהן", "בהמה", "ראויה", "לגבי", "מזבח", "זכרים", "ונקבות"]
def paragraph14 : List String := ["ר\"א", "אומר", "זכרים", "ימכרו", "לצרכי", "עולות", "ונקבות", "ימכרו", "לצרכי", "שלמים", "ודמיהן", "יפלו", "עם", "שאר", "נכסים", "לבדק", "הבית"]

def words : List String := paragraph13 ++ paragraph14
abbrev treasury125 (other male female : Nat) := other + (male + female)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 1 = ["ר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 8 = ["המקדיש", "נכסיו", "והיה", "בהן", "בהמה", "ראויה", "לגבי", "מזבח"] ∧
     (words.drop 12).take 10 = ["ר\"א", "אומר", "זכרים", "ימכרו", "לצרכי", "עולות", "ונקבות", "ימכרו", "לצרכי", "שלמים"]) ∧
    ((paragraph14.drop 3).take 2 = (paragraph14.drop 7).take 2 ∧ paragraph14[5]? = some "עולות" ∧ paragraph14[9]? = some "שלמים") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o m f : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 7 = ["ודמיהן", "יפלו", "עם", "שאר", "נכסים", "לבדק", "הבית"]) ∧
    (treasury125 o m f = treasury125 o f m ∧ treasury125 o m f - o = m + f) := by
  refine ⟨by decide, ?_⟩
  unfold treasury125
  omega

end Talmud.TwoSalesOneMaintenanceFund
