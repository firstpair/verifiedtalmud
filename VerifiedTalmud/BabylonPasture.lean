import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BabylonPasture
open Catalog
set_option autoImplicit false

def extension (p : Person) (a t : Nat) := p=«rav» ∧ a≤t

def attribution13 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "עשינו", "עצמנו", "בבבל", "כארץ", "ישראל", "לבהמה", "דקה", "א\"ל", "רב", "אדא", "בר", "אהבה", "לרב", "הונא", "דידך", "מאי"]
def attribution14 : List String := ["א\"ל", "דידן", "קא", "מינטרא", "להו", "חובה", "א\"ל", "חובה", "תקברינהו", "לבנה", "כולה", "שניה", "דרב", "אדא", "בר", "אהבה", "לא", "אקיים", "זרעא", "לרב", "הונא", "מחובה", "איכא", "דאמרי", "אמר", "רב", "הונא", "אמר", "רב", "עשינו", "עצמנו", "בבבל", "כארץ", "ישראל", "לבהמה", "דקה", "מכי", "אתא", "רב", "לבבל"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution13.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution13.drop 13).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rav-huna» then decide ((attribution13.drop 17).take 2 = ["לרב", "הונא"]) else
  if p = «hova-wife-of-rav-huna» then decide ((attribution14.drop 4).take 2 = ["להו", "חובה"]) else
  false

theorem compare (a t b : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rav-huna» = true ∧
     participant «hova-wife-of-rav-huna» = true) ∧
    (extension «rav» a t ∧ ¬extension «rav» b t ↔ a≤t ∧ t<b) := by
  refine ⟨by decide, ?_⟩
  unfold extension at *
  grind

theorem propagate (a t k : Nat) (h : extension «rav» a t) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rav-huna» = true ∧
     participant «hova-wife-of-rav-huna» = true) ∧
    (extension «rav» a (t+k) ∧ (extension «rav» (a+k) t ↔ k≤t-a)) := by
  refine ⟨by decide, ?_⟩
  unfold extension at *
  grind

end Talmud.BabylonPasture
