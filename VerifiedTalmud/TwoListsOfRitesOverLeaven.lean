import VerifiedTalmud.Catalog
/-! 63b:15. Under the baraita following Rabbi Yehuda’s exchange, take the relevant holder of leaven as fixed. Model its affirmative list together with its two exclusions, without attributing the entire list to Rabbi Yehuda. Compare just pinching and burning with the earlier baraita supporting Rav Pappa. One change adds liability, the other removes it, giving the two difficulties raised on the next side. -/
namespace Talmud.TwoListsOfRitesOverLeaven
open Catalog

def words : List String := ["ואחד", "השוחט", "ואחד", "הזורק", "ואחד", "המולק", "ואחד", "המזה", "חייב", "אבל", "הקומץ", "את", "המנחה", "אינו", "עובר", "בלא", "תעשה", "המקטיר", "את", "האימורין", "אינו", "עובר", "בלא", "תעשה"]
def context63bp13 : List String := ["תניא", "כוותיה", "דרב", "פפא", "השוחט", "את", "הפסח", "על", "החמץ", "עובר", "בל\"ת", "אימתי", "בזמן", "שהוא", "לשוחט", "או", "לזורק", "או", "לאחד", "מבני", "חבורה", "היה", "לאחד", "בסוף", "העולם", "אין", "זקוק", "לו", "ואחד", "השוחט", "ואחד", "הזורק", "ואחד", "המקטיר", "חייב", "אבל", "המולק", "את", "העוף", "בארבעה", "עשר", "אינו", "עובר", "בלא", "כלום"]
def context63bp14 : List String := ["ורמינהי", "השוחט", "את", "הפסח", "על", "החמץ", "עובר", "בלא", "תעשה", "ר'", "יהודה", "אומר", "אף", "התמיד", "אמרו", "לו", "לא", "אמרו", "אלא", "בפסח", "בלבד", "אימתי", "בזמן", "שיש", "לשוחט", "או", "לזורק", "או", "לאחד", "מבני", "חבורה", "היה", "לאחד", "בסוף", "העולם", "אין", "זקוק", "לו"]
def context64ap1 : List String := ["קשיא", "מליקה", "אמליקה", "קשיא", "הקטרה", "אהקטרה"]


inductive Rite where
  | slaughter | cast | pinch | sprinkle | handful | burn
  deriving DecidableEq
def liable (festival compareBurn : Bool) : Rite → Bool
  | .handful => false
  | .burn => compareBurn
  | .pinch | .sprinkle => festival
  | .slaughter | .cast => true

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context63bp13.drop 2).take 2 = ["דרב", "פפא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((context63bp14.drop 10).take 4 = ["יהודה", "אומר", "אף", "התמיד"]) else
  false

theorem secondList (x : Rite) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["ואחד", "השוחט", "ואחד", "הזורק", "ואחד", "המולק", "ואחד", "המזה", "חייב"] ∧
     (words.drop 9).take 8 = ["אבל", "הקומץ", "את", "המנחה", "אינו", "עובר", "בלא", "תעשה"]) ∧
    (liable true false x = false ↔ x = .handful ∨ x = .burn) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem oppositeDirections :
    (inPassage «rav-pappa» = true ∧
     (context63bp13.drop 32).take 3 = ["ואחד", "המקטיר", "חייב"] ∧
     (context63bp13.drop 35).take 10 = ["אבל", "המולק", "את", "העוף", "בארבעה", "עשר", "אינו", "עובר", "בלא", "כלום"] ∧
     (context64ap1.drop 0).take 6 = ["קשיא", "מליקה", "אמליקה", "קשיא", "הקטרה", "אהקטרה"] ∧
     (words.drop 17).take 7 = ["המקטיר", "את", "האימורין", "אינו", "עובר", "בלא", "תעשה"]) ∧
    (liable false true .pinch = false ∧ liable true false .pinch = true ∧ liable false true .burn = true ∧ liable true false .burn = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoListsOfRitesOverLeaven
