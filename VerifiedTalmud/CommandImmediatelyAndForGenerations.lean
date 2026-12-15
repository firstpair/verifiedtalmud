import VerifiedTalmud.Catalog
/-! 29a:13. The school treats it as an exhortation already in force at the time of the command. Zero denotes that first generation. No. The next generation after any given generation remains within its scope. The model concerns this expression alone. -/
namespace Talmud.CommandImmediatelyAndForGenerations
open Catalog

def words : List String := ["אשכחן", "מיד", "לדורות", "מנלן", "תנא", "דבי", "ר'", "ישמעאל", "כל", "מקום", "שנאמר", "צו", "אינו", "אלא", "זירוז", "מיד", "ולדורות"]

abbrev urged (command : Bool) (generation : Nat) := command && (decide (generation = 0) || decide (0 < generation))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 8 = ["תנא", "דבי", "ר'", "ישמעאל", "כל", "מקום", "שנאמר", "צו"]) ∧
    (urged true 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 3 = ["זירוז", "מיד", "ולדורות"]) ∧
    (urged true (n+1) = true) := by
  refine ⟨by decide, ?_⟩
  simp [urged]

end Talmud.CommandImmediatelyAndForGenerations
