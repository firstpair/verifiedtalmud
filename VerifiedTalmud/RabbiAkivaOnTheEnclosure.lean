import VerifiedTalmud.Catalog
/-! 23a:16. The flags mark Rabbi Akiva’s view and a sign of dwelling. Rabbi Akiva permits carrying even with none of the signs. The first Tanna requires a sign of dwelling; without it carrying is forbidden. -/
namespace Talmud.RabbiAkivaOnTheEnclosure
open Catalog

def words : List String := ["רבי", "עקיבא", "אומר", "אפילו", "אין", "בה", "אחד", "מכל", "אלו", "מטלטלין", "בתוכה:"]

abbrev mayCarry (akivasView hasDwellingSign : Bool) : Bool := akivasView || hasDwellingSign

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["רבי", "עקיבא", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 3).take 6 = ["אפילו", "אין", "בה", "אחד", "מכל", "אלו"]) ∧
    (mayCarry true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["רבי", "עקיבא", "אומר", "אפילו"]) ∧
    (mayCarry false false = false ∧ mayCarry a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RabbiAkivaOnTheEnclosure
