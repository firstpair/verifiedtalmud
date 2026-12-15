import VerifiedTalmud.Catalog
/-! 49b:4. The first flag marks ritual slaughter, the second killing by stabbing. Slaughter requires a blessing and stabbing does not; the Gemara presents his words against the ignorant as an overstatement. Rabbi Elazar is the Amora Rabbi Elazar ben Pedat. They asked him to say “slaughter” instead; slaughter carries a blessing whatever else is done. -/
namespace Talmud.BlessingOverSlaughterNotStabbing
open Catalog

def words : List String := ["אמר", "רבי", "אלעזר", "עם", "הארץ", "מותר", "לנוחרו", "ביום", "הכיפורים", "שחל", "להיות", "בשבת", "אמרו", "לו", "תלמידיו", "ר'", "אמור", "לשוחטו", "אמר", "להן", "זה", "טעון", "ברכה", "וזה", "אינו", "טעון", "ברכה:"]

abbrev needsBlessing (slaughter stab : Bool) : Bool := slaughter && !stab

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 1 = ["אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 6 = ["זה", "טעון", "ברכה", "וזה", "אינו", "טעון"]) ∧
    (needsBlessing true false = true ∧ needsBlessing false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 16).take 2 = ["אמור", "לשוחטו"]) ∧
    (needsBlessing true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.BlessingOverSlaughterNotStabbing
