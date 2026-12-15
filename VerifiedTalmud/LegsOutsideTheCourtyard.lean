import VerifiedTalmud.Catalog
/-! 25b:20. The first flag marks that the legs were cut off before slaughter, the second that the animal stands inside with its legs outside the courtyard. Rabbi Ammi reports Rabbi Elazar on an animal inside whose legs are outside. The flags are as above. If one cut off the legs and then slaughtered, the offering is fit. -/
namespace Talmud.LegsOutsideTheCourtyard
open Catalog

def words : List String := ["אמר", "רבי", "אמי", "אמר", "רבי", "אלעזר", "היא", "בפנים", "ורגליה", "בחוץ", "חתך", "ואח\"כ", "שחט", "כשירה"]

abbrev fitOffering (legsCutFirst legsOutside : Bool) : Bool := !legsOutside || legsCutFirst

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "אמי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 4 = ["אמר", "רבי", "אלעזר", "היא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 5 = ["היא", "בפנים", "ורגליה", "בחוץ", "חתך"]) ∧
    (fitOffering b false = true ∧ fitOffering false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 12).take 2 = ["שחט", "כשירה"]) ∧
    (fitOffering true true = true ∧ fitOffering true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.LegsOutsideTheCourtyard
