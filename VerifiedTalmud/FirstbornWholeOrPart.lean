import VerifiedTalmud.Catalog
/-! 3a:9–10. Count the gentile partner’s share in any units. The Rabbis require the whole animal to belong to an Israelite. The model follows the two readings of the word “all” as the Gemara states them. For Rabbi Yehuda any Israelite part suffices in this reading. The Israelite part is assumed present. -/
namespace Talmud.FirstbornWholeOrPart
open Catalog

def paragraph9 : List String := ["וחכמים", "אומרים", "כל", "זמן", "שיד", "העובד", "כוכבים", "כו':", "אמר", "רבי", "יהושע", "ושניהם", "מקרא", "אחד", "דרשו", "(שמות", "יג,", "ב)", "כל", "בכור"]
def paragraph10 : List String := ["רבנן", "סברי", "בכור", "מקצת", "בכור", "משמע", "כתב", "רחמנא", "כל", "עד", "דאיכא", "כוליה", "ורבי", "יהודה", "סבר", "בכור", "כוליה", "בכור", "משמע", "כתב", "רחמנא", "כל", "דאפילו", "כל", "דהוא"]

def words : List String := paragraph9 ++ paragraph10
abbrev rabbisExempt (gentileShare : Nat) := decide (0 < gentileShare)
abbrev yehudaExempt (_gentileShare : Nat) := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 1 = ["יהודה"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 10).take 1 = ["יהושע"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 22).take 10 = ["בכור", "מקצת", "בכור", "משמע", "כתב", "רחמנא", "כל", "עד", "דאיכא", "כוליה"]) ∧
    (rabbisExempt g = true ↔ 0 < g) := by
  refine ⟨by decide, ?_⟩
  simp [rabbisExempt]

theorem consequence (g : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 35).take 10 = ["בכור", "כוליה", "בכור", "משמע", "כתב", "רחמנא", "כל", "דאפילו", "כל", "דהוא"]) ∧
    (rabbisExempt g ≠ yehudaExempt g ↔ 0 < g) := by
  refine ⟨by decide, ?_⟩
  simp [rabbisExempt, yehudaExempt]
  omega

end Talmud.FirstbornWholeOrPart
