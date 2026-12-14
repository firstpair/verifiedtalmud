import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 17b:3–4. The flags mark blood of the chamber and blood found in the vestibule, which is impure out of doubt. Only blood of the upper room is pure. Measure depth from the outside along one line, as in the description Rabba bar Rav Huna overheard. -/
namespace Talmud.ChamberAndVestibule
open Catalog

def paragraph3 : List String := ["דם", "החדר", "טמא", "דם", "העלייה", "טהור", "נמצא", "בפרוזדור", "ספקו", "טמא", "לפי", "שחזקתו", "מן", "המקור"]
def paragraph4 : List String := ["גמ׳", "רמי", "בר", "שמואל", "ורב", "יצחק", "בריה", "דרב", "יהודה", "תנו", "נדה", "בי", "רב", "הונא", "אשכחינהו", "רבה", "בר", "רב", "הונא", "דיתבי", "וקאמרי", "החדר", "מבפנים", "והפרוזדור", "מבחוץ", "ועלייה", "בנויה", "על", "שתיהן", "ולול", "פתוח", "בין", "עלייה", "לפרוזדור"]

def words : List String := paragraph3 ++ paragraph4
abbrev impure (chamber vestibule : Bool) := chamber || vestibule

def inPassage (p : Person) : Bool :=
  if p = «rami-b-shmuel» then decide ((words.drop 15).take 3 = ["רמי", "בר", "שמואל"]) else
  if p = «rabbah-b-rav-huna» then decide ((words.drop 29).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rav-huna» then decide ((words.drop 25).take 3 = ["בי", "רב", "הונא"]) else
  false

theorem textualCase (c v : Bool) :
    (inPassage «rami-b-shmuel» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 6 = ["דם", "החדר", "טמא", "דם", "העלייה", "טהור"] ∧
     (words.drop 8).take 2 = ["ספקו", "טמא"]) ∧
    (impure c v = false ↔ c = false ∧ v = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases v <;> decide

theorem consequence (vestibule chamber : Nat) :
    (inPassage «rami-b-shmuel» = true ∧
     inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 35).take 4 = ["החדר", "מבפנים", "והפרוזדור", "מבחוץ"]) ∧
    (vestibule < chamber → vestibule ≠ chamber ∧ ¬ chamber < vestibule) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ChamberAndVestibule
