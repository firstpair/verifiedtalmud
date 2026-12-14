import VerifiedTalmud.Catalog
/-! 67b:3–5. It includes one who had a seminal emission; whether he is sent out like a zav rests on the analogy (second flag). Following Rabbi Natan in Rabbi Yishmael’s name, a zav’s flow need only seal the opening, so the emission is compared to a zav; with the analogy, the result follows the first flag. -/
namespace Talmud.EmissionLikeAZavForTheCamp
open Catalog

def paragraph3 : List String := ["אמר", "קרא", "זב", "וכל", "זב", "לרבות", "בעל", "קרי", "ומצורע", "חמור", "מבעל", "קרי"]
def paragraph4 : List String := ["ומאי", "חומריה", "כדאמרן", "אדרבה", "בעל", "קרי", "חמור", "שכן", "מטמא", "במשהו"]
def paragraph5 : List String := ["סבר", "לה", "כר'", "נתן", "דתניא", "ר'", "נתן", "אומר", "משום", "ר'", "ישמעאל", "זב", "צריך", "כחתימת", "פי", "האמה", "ולא", "הודו", "לו", "חכמים", "ואיתקש", "ליה", "בעל", "קרי", "לזב"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev sentOutLikeZav (seminalEmission natanAnalogy : Bool) := seminalEmission && natanAnalogy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 28).take 3 = ["נתן", "אומר", "משום"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 32).take 3 = ["ישמעאל", "זב", "צריך"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 3 = ["לרבות", "בעל", "קרי"]) ∧
    (sentOutLikeZav true n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 42).take 5 = ["ואיתקש", "ליה", "בעל", "קרי", "לזב"]) ∧
    (sentOutLikeZav e true = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EmissionLikeAZavForTheCamp
