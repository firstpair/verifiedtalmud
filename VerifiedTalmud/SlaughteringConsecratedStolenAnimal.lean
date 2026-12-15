import VerifiedTalmud.Catalog
/-! 76a:2–4. The first flag marks an animal he consecrated, the second consecrated property for which the owner bears responsibility. When he slaughtered, he slaughtered Temple property, not the owner’s, so he is liable only if it still counts as the owner’s. The flags are as before. Rabbi Shimon (ר״ש in a baraita, taken as Rabbi Shimon bar Yoḥai) holds that consecrated property the owner must replace remains in the owner’s domain, so he is liable whether or not it was consecrated. -/
namespace Talmud.SlaughteringConsecratedStolenAnimal
open Catalog

def paragraph2 : List String := ["גנב", "והקדיש", "ואחר", "כך", "טבח", "ומכר", "כו':", "אמרי", "בשלמא", "אטביחה", "לא", "מחייב", "דכי", "קא", "טבח", "דהקדש", "קא", "טבח", "ולא", "דמריה", "קא", "טבח"]
def paragraph3 : List String := ["אלא", "אהקדש", "ליחייב", "מה", "לי", "מכרו", "להדיוט", "מה", "לי", "מכרו", "לשמים"]
def paragraph4 : List String := ["הא", "מני", "ר\"ש", "היא", "דאמר", "קדשים", "שחייב", "באחריותן", "ברשותיה", "דמריה", "קיימי"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev liableSlaughter (consecrated ownerResponsible : Bool) : Bool := !consecrated || ownerResponsible

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 35).take 1 = ["ר\"ש"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 7 = ["דהקדש", "קא", "טבח", "ולא", "דמריה", "קא", "טבח"]) ∧
    (liableSlaughter true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 38).take 6 = ["קדשים", "שחייב", "באחריותן", "ברשותיה", "דמריה", "קיימי"]) ∧
    (liableSlaughter c true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SlaughteringConsecratedStolenAnimal
