import VerifiedTalmud.Catalog
/-! 60b:9–10. The synagogue is dangerous for one person alone where children do not read and ten do not pray; the school-children condition is not modeled. The flags mark that the dogs are playing and that there is a female among them. Playing dogs signal that Elijah the prophet has come, provided there is no female among them. -/
namespace Talmud.DogsCryingDogsPlaying
open Catalog

def paragraph9 : List String := ["ת\"ר", "דבר", "בעיר", "אל", "יכנס", "אדם", "יחיד", "לבית", "הכנסת", "שמלאך", "המות", "מפקיד", "שם", "כליו", "וה\"מ", "היכא", "דלא", "קרו", "ביה", "דרדקי", "ולא", "מצלו", "ביה", "עשרה"]
def paragraph10 : List String := ["ת\"ר", "כלבים", "בוכים", "מלאך", "המות", "בא", "לעיר", "כלבים", "משחקים", "אליהו", "הנביא", "בא", "לעיר", "וה\"מ", "דלית", "בהו", "נקבה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev dangerous (aloneCount worshippers : Nat) : Prop := aloneCount = 1 ∧ worshippers < 10
abbrev elijahSign (playing femalePresent : Bool) : Bool := playing && !femalePresent

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 33).take 3 = ["אליהו", "הנביא", "בא"]) else
  false

theorem textualCase (w : Nat) :
    (inPassage «elijah» = true ∧
     (words.drop 20).take 4 = ["ולא", "מצלו", "ביה", "עשרה"]) ∧
    (dangerous 1 w ↔ w < 10) := by
  refine ⟨by decide, ?_⟩
  unfold dangerous
  omega

theorem consequence (p : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 31).take 6 = ["כלבים", "משחקים", "אליהו", "הנביא", "בא", "לעיר"]) ∧
    (elijahSign true false = true ∧ elijahSign p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.DogsCryingDogsPlaying
