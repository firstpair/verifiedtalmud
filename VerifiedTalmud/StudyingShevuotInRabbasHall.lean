import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36b:19. Three students are named (Rav Aḥa bar Huna, Rav Shmuel son of Rabba bar bar Ḥana and Rav Yitzḥak son of Rav Yehuda) and Rav Kahana met them: four in all. The flags mark that they studied Shevuot and that they did so in the study hall of Rabba, taken to be Rabba bar Naḥmani. Both hold in the account. -/
namespace Talmud.StudyingShevuotInRabbasHall
open Catalog

def words : List String := ["גמ׳", "רב", "אחא", "בר", "הונא", "ורב", "שמואל", "בריה", "דרבה", "בר", "בר", "חנה", "ורב", "יצחק", "בריה", "דרב", "יהודה", "תנו", "שבועות", "בי", "רבה", "פגע", "בהו", "רב", "כהנא", "אמר"]

abbrev groupSize (students visitors : Nat) : Nat := students + visitors
abbrev inRabbasHall (studiedShevuot atRabba : Bool) : Bool := studiedShevuot && atRabba

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 1).take 4 = ["רב", "אחא", "בר", "הונא"]) else
  if p = «rav-yitzhak-b-rav-yehudah» then decide ((words.drop 12).take 5 = ["ורב", "יצחק", "בריה", "דרב", "יהודה"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 20).take 1 = ["רבה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-shmuel-b-rabba-b-bar-hana» then decide ((words.drop 5).take 7 = ["ורב", "שמואל", "בריה", "דרבה", "בר", "בר", "חנה"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 23).take 2 = ["רב", "כהנא"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 8).take 4 = ["דרבה", "בר", "בר", "חנה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 15).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase (s v : Nat) :
    (participant «rav-shmuel-b-rabba-b-bar-hana» = true ∧
     participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    ((inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 4 = ["תנו", "שבועות", "בי", "רבה"]) ∧
    (s = 3 → v = 1 → groupSize s v = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold groupSize
  omega

theorem consequence (s a : Bool) :
    (participant «rav-shmuel-b-rabba-b-bar-hana» = true ∧
     participant «rav-kahana-unspecified-bavli» = true ∧
     participant «rabbah-bar-bar-chanah» = true ∧
     participant «rav-yehudah-b-yechezkel» = true) ∧
    ((inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 21).take 4 = ["פגע", "בהו", "רב", "כהנא"]) ∧
    (inRabbasHall s a = true ↔ s = true ∧ a = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.StudyingShevuotInRabbasHall
