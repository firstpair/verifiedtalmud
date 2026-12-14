import VerifiedTalmud.Catalog
/-! 28b:15. The first flag says the pedestrian stumbled on the stone, the second that his flask broke against it. Stumbling on the stone and breaking on it makes the stone’s owner liable. Rabbi Elazar is taken as the Amora Rabbi Elazar ben Pedat, identification assumed. Even one who stumbled on the ground and broke his flask on the stone is owed payment, in accordance with Rabbi Natan; only where the stone caused the breakage does liability follow. -/
namespace Talmud.StumbledOnGroundBrokeOnStone
open Catalog

def words : List String := ["איכא", "דאמרי", "א\"ר", "אלעזר", "לא", "תימא", "בנתקל", "באבן", "ונשוף", "באבן", "הוא", "דמחייב", "אבל", "נתקל", "בקרקע", "ונשוף", "באבן", "פטור", "אלא", "אפילו", "נתקל", "בקרקע", "ונשוף", "באבן", "חייב", "כמאן", "כר'", "נתן:"]

abbrev liable (stumbledOnStone brokeOnStone : Bool) : Bool := brokeOnStone

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 4 = ["איכא", "דאמרי", "א\"ר", "אלעזר"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 25).take 3 = ["כמאן", "כר'", "נתן:"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 4).take 8 = ["לא", "תימא", "בנתקל", "באבן", "ונשוף", "באבן", "הוא", "דמחייב"]) ∧
    (liable true true = true ∧ liable s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 18).take 7 = ["אלא", "אפילו", "נתקל", "בקרקע", "ונשוף", "באבן", "חייב"]) ∧
    (liable false true = true ∧ liable s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StumbledOnGroundBrokeOnStone
