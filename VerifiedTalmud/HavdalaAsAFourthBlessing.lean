import VerifiedTalmud.Catalog
/-! 33a:24. The first flag marks Rabbi Akiva’s view, the second the prayer at the end of Shabbat. Rabbi Akiva has havdala said as a blessing of its own. The variable is the number of opening blessings before it, three in the Amida. Rabbi Akiva’s separate blessing follows them, as the fourth. -/
namespace Talmud.HavdalaAsAFourthBlessing
open Catalog

def words : List String := ["רבי", "עקיבא", "אומר", "אומרה", "ברכה", "רביעית", "כו':"]

abbrev ownBlessing (akiva sabbathEnd : Bool) : Bool := akiva && sabbathEnd
abbrev position (opening : Nat) : Nat := opening + 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 3 = ["רבי", "עקיבא", "אומר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["רבי", "עקיבא", "אומר", "אומרה"]) ∧
    (ownBlessing true true = true ∧ ownBlessing false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 2 = ["ברכה", "רביעית"]) ∧
    (position b = b + 1 ∧ position 3 = 4) := by
  refine ⟨by decide, ?_⟩
  unfold position
  omega

end Talmud.HavdalaAsAFourthBlessing
