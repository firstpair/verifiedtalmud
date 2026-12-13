import VerifiedTalmud.Catalog
/-! 19a:3. Taking the cubit in handbreadths as a positive parameter, any distance meeting the four-cubit requirement meets the three-handbreadth minimum for soaking. The measurements give different answers from three handbreadths up to but excluding four cubits. Rav Naḥman assigns the measurements to different operations. -/
namespace Talmud.TwoLaundryBasins
open Catalog

def words : List String := ["ואיכא", "דרמי", "להו", "מירמי", "תנן", "נברכת", "הכובסין", "ג'", "טפחים", "והתניא", "ארבע", "אמות", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לא", "קשיא", "כאן", "מן", "המחמצן", "כאן", "מן", "הנדיין", "רב", "חייא", "בריה", "דרב", "אויא", "מתני", "לה", "בהדיא", "אלא", "אם", "כן", "הרחיק", "משפת", "מחמצן", "ולכותל", "ג'", "טפחים:"]

def soaking (distance : Nat) := 3 ≤ distance
def rinsing (distance cubit : Nat) := 4 * cubit ≤ distance

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 13).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 16).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (d c : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 5).take 7 = ["נברכת", "הכובסין", "ג'", "טפחים", "והתניא", "ארבע", "אמות"] ∧
     (words.drop 21).take 6 = ["כאן", "מן", "המחמצן", "כאן", "מן", "הנדיין"]) ∧
    (1 ≤ c → rinsing d c → soaking d) := by
  refine ⟨by decide, ?_⟩
  unfold soaking rinsing
  omega

theorem consequence (d c : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 39).take 5 = ["משפת", "מחמצן", "ולכותל", "ג'", "טפחים:"] ∧
     (words.drop 21).take 6 = ["כאן", "מן", "המחמצן", "כאן", "מן", "הנדיין"]) ∧
    ((soaking d ∧ ¬ rinsing d c) ↔ 3 ≤ d ∧ d < 4 * c) := by
  refine ⟨by decide, ?_⟩
  unfold soaking rinsing
  omega

end Talmud.TwoLaundryBasins
