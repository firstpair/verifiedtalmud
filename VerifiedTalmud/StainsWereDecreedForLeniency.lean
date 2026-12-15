import VerifiedTalmud.Catalog
/-! 58b:7–8. By Torah law blood in her flesh renders her impure, not a stain; the Sages decreed stain impurity to be lenient. The flags mark blood in the flesh and a stain attributable to another source. A round stain is attributed to a crushed louse and she is pure; an elongated stain is impure. The statement is that of Rabbi Elazar son of Rabbi Tzadok, not named because the catalog’s two entries for him cannot be told apart. -/
namespace Talmud.StainsWereDecreedForLeniency
open Catalog

def paragraph7 : List String := ["ראה", "תלמידיו", "מסתכלין", "זה", "בזה", "אמר", "להם", "מה", "הדבר", "קשה", "בעיניכם", "שלא", "אמרו", "חכמים", "הדבר", "להחמיר", "אלא", "להקל", "שנאמר", "(ויקרא", "טו,", "יט)", "ואשה", "כי", "תהיה", "זבה", "דם", "יהיה", "זובה", "בבשרה", "דם", "ולא", "כתם"]
def paragraph8 : List String := ["עד", "שהוא", "נתון", "תחת", "הכר", "ונמצא", "עליו", "דם", "עגול", "טהור", "משוך", "טמא", "דברי", "ר\"א", "ברבי", "צדוק"]

def words : List String := paragraph7 ++ paragraph8
abbrev stainImpure (inFlesh attributable : Bool) : Bool := inFlesh || !attributable
abbrev clothImpure (roundStain underPillow : Bool) : Bool := !(roundStain && underPillow)

theorem textualCase (a : Bool) :
    ((words.drop 30).take 3 = ["דם", "ולא", "כתם"]) ∧
    (stainImpure false a = !a ∧ stainImpure true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 40).take 5 = ["דם", "עגול", "טהור", "משוך", "טמא"]) ∧
    (clothImpure true true = false ∧ clothImpure false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StainsWereDecreedForLeniency
