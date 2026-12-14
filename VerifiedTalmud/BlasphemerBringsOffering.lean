import VerifiedTalmud.Catalog
/-! 7b:1. The first flag marks a penalty of karet stated for the sin; the second marks that it is stated where the Torah discusses an offering. Since karet had to be written somewhere, writing it beside the offering is taken as a sign that an offering is brought. Without that placement there is no offering. -/
namespace Talmud.BlasphemerBringsOffering
open Catalog

def words : List String := ["הכי", "קאמר", "מגדף", "מביא", "קרבן", "הואיל", "ובא", "בו", "כרת", "במקום", "קרבן", "דברי", "ר\"ע", "קסבר", "מיגו", "דבעי", "מכתב", "כרת", "בעלמא", "וכתיב", "כרת", "במקום", "קרבן", "שמע", "מינה", "מייתי", "קרבן"]

abbrev bringsOffering (karetWritten besideOffering : Bool) : Bool := karetWritten && besideOffering

theorem textualCase (b : Bool) :
    ((words.drop 2).take 9 = ["מגדף", "מביא", "קרבן", "הואיל", "ובא", "בו", "כרת", "במקום", "קרבן"]) ∧
    (bringsOffering true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (k : Bool) :
    ((words.drop 14).take 9 = ["מיגו", "דבעי", "מכתב", "כרת", "בעלמא", "וכתיב", "כרת", "במקום", "קרבן"]) ∧
    (bringsOffering k false = false ∧ bringsOffering true true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.BlasphemerBringsOffering
