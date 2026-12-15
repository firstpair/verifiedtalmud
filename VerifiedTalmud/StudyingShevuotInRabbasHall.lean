import VerifiedTalmud.Catalog
/-! 36b:19. Three students are named (Rav Aḥa bar Huna, Rav Shmuel son of Rabba bar bar Ḥana and Rav Yitzḥak son of Rav Yehuda) and Rav Kahana met them: four in all. Rav Kahana is left unnamed (his catalog entries are not yet split); Rav Shmuel son of Rabba bar bar Ḥana has no catalog entry. The flags mark that they studied Shevuot and that they did so in the study hall of Rabba, taken to be Rabba bar Naḥmani. Both hold in the account. -/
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

theorem textualCase (s v : Nat) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 17).take 4 = ["תנו", "שבועות", "בי", "רבה"]) ∧
    (s = 3 → v = 1 → groupSize s v = 4) := by
  refine ⟨by decide, ?_⟩
  unfold groupSize
  omega

theorem consequence (s a : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-yitzhak-b-rav-yehudah» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 21).take 4 = ["פגע", "בהו", "רב", "כהנא"]) ∧
    (inRabbasHall s a = true ↔ s = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

end Talmud.StudyingShevuotInRabbasHall
