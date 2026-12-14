import VerifiedTalmud.Catalog
/-! 16a:1–2. The first flag records that the last clause teaches a provisional guilt offering for doubt; the second that Rabbi Akiva requires one. He does, and the clause is silent. Rabbi Akiva appears only as an abbreviation and is not named. One for each lapse, which the Gemara takes as proof that Rabbi Yehoshua accepted the argument. -/
namespace Talmud.FiveLapsesFiveSinOfferings
open Catalog

def paragraph1 : List String := ["ואילו", "על", "ספיקו", "מביא", "אשם", "תלוי", "לא", "קתני", "מני", "הא", "אילימא", "ר\"ע", "ליתני", "נמי", "סיפא", "ועל", "ספיקן", "מביא", "אשם", "תלוי", "דהתנן", "ר\"ע", "מחייב", "על", "ספק", "מעילה", "אשם", "תלוי"]
def paragraph2 : List String := ["אלא", "לאו", "רבי", "יהושע", "היא", "וקתני", "בה'", "העלמות", "מביא", "ה'", "חטאות", "וש\"מ", "קיבלה", "מיניה"]

def words : List String := paragraph1 ++ paragraph2
abbrev offerings (lapses : Nat) := lapses
abbrev fitsAkiva (teachesDoubtOffering akivaRequiresIt : Bool) := teachesDoubtOffering || !akivaRequiresIt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 30).take 3 = ["רבי", "יהושע", "היא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 12).take 8 = ["ליתני", "נמי", "סיפא", "ועל", "ספיקן", "מביא", "אשם", "תלוי"]) ∧
    (fitsAkiva false true = false ∧ (fitsAkiva t true = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 35).take 2 = ["העלמות", "מביא"]) ∧
    (offerings 5 = 5 ∧ (n = 5 → offerings n = n)) := by
  refine ⟨by decide, ?_⟩
  unfold offerings
  omega

end Talmud.FiveLapsesFiveSinOfferings
