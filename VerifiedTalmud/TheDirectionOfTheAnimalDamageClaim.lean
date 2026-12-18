import VerifiedTalmud.Catalog
/-! 57b:15. Rav’s cited case concerns a produce owner resisting a claim for injury to the animal itself. Treat the proposed extension to damage caused by the animal as a separate premise. Compare the limited defense with its proposed extension. Failure of this argument alone settles no other ground for exemption. -/
namespace Talmud.TheDirectionOfTheAnimalDamageClaim
open Catalog

def words : List String := ["אמרי", "הכי", "השתא", "אימור", "דאמר", "רב", "התם", "היה", "לה", "שלא", "תאכל", "היכא", "דאיתזקא", "היא", "דמצי", "א\"ל", "מריה", "דפירי", "לא", "משלמנא", "היה", "לה", "שלא", "תאכל", "לאזוקי", "היא", "אחריני", "דפטירה", "לשלומי", "מי", "אמר"]

abbrev defense1406 (selfDamage extended : Bool) := selfDamage || extended

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 5).take 1 = ["רב"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 3).take 11 = ["אימור", "דאמר", "רב", "התם", "היה", "לה", "שלא", "תאכל", "היכא", "דאיתזקא", "היא"]) ∧
    (defense1406 true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 24).take 7 = ["לאזוקי", "היא", "אחריני", "דפטירה", "לשלומי", "מי", "אמר"]) ∧
    (defense1406 s true ≠ defense1406 s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheDirectionOfTheAnimalDamageClaim
