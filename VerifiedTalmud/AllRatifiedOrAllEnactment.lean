import VerifiedTalmud.Catalog
/-! 15b:3–4. The first flag says the bill is validated wholly by ordinary ratification, the second wholly by the Sages’ enactment for agents. A mixture of the two is invalid. The number is the signatures he saw signed, of the two required. -/
namespace Talmud.AllRatifiedOrAllEnactment
open Catalog

def paragraph3 : List String := ["אלא", "אמר", "רב", "אשי", "אפילו", "אומר", "אני", "הוא", "עד", "שני", "פסול", "מאי", "טעמא", "או", "כולו", "בקיום", "הגט", "או", "כולו", "בתקנת", "חכמים"]
def paragraph4 : List String := ["תנן", "בפני", "נכתב", "כולו", "בפני", "נחתם", "חציו", "פסול", "אידך", "חציו", "היכי", "דמי", "אילימא", "דליכא", "דקא", "מסהיד", "עליה", "כלל", "השתא", "אחד", "אומר", "בפני", "נכתב", "ואחד", "אומר", "בפני", "נחתם", "דהאי", "קמסהיד", "אכולה", "כתיבה", "והאי", "קמסהיד", "אכולה", "חתימה", "פסול", "חציו", "מיבעיא"]

def words : List String := paragraph3 ++ paragraph4
abbrev validGet (allRatification allEnactment : Bool) := allRatification || allEnactment
abbrev fullySigned (seen : Nat) : Prop := seen = 2

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 4 = ["אלא", "אמר", "רב", "אשי"]) else
  false

theorem textualCase (r e : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 13).take 8 = ["או", "כולו", "בקיום", "הגט", "או", "כולו", "בתקנת", "חכמים"]) ∧
    (validGet r e = true ↔ r = true ∨ e = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases e <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 22).take 7 = ["בפני", "נכתב", "כולו", "בפני", "נחתם", "חציו", "פסול"]) ∧
    (n = 1 → ¬ fullySigned n) := by
  refine ⟨by decide, ?_⟩
  unfold fullySigned
  omega

end Talmud.AllRatifiedOrAllEnactment
