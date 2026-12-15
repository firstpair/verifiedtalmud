import VerifiedTalmud.Catalog
/-! 71a:2–3. The flags say he ate meat and drank wine. Any other food or drink does not count, so both are needed, as “a glutton and a drunkard” says. One who sleeps in the study hall has his Torah torn to shreds. The first flag says he sleeps, the second that it is in the study hall. -/
namespace Talmud.MeatWineAndTornGarments
open Catalog

def paragraph2 : List String := ["אינו", "נעשה", "בן", "סורר", "ומורה", "עד", "שיאכל", "בשר", "וישתה", "יין:", "תנו", "רבנן", "אכל", "כל", "מאכל", "ולא", "אכל", "בשר", "שתה", "כל", "משקה", "ולא", "שתה", "יין", "אינו", "נעשה", "בן", "סורר", "ומורה", "עד", "שיאכל", "בשר", "וישתה", "יין", "שנאמר", "זולל", "וסובא"]
def paragraph3 : List String := ["ואע\"פ", "שאין", "ראייה", "לדבר", "זכר", "לדבר", "שנאמר", "(משלי", "כג,", "כ)", "אל", "תהי", "בסובאי", "יין", "בזוללי", "בשר", "למו", "ואומר", "(משלי", "כג,", "כא)", "כי", "סובא", "וזולל", "יורש", "וקרעים", "תלביש", "נומה", "אמר", "ר'", "זירא", "כל", "הישן", "בבית", "המדרש", "תורתו", "נעשית", "לו", "קרעים", "קרעים", "שנאמר", "וקרעים", "תלביש", "נומה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev rebellious (meat wine : Bool) : Bool := meat && wine
abbrev tornTorah (sleeps inStudyHall : Bool) : Bool := sleeps && inStudyHall

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 65).take 3 = ["אמר", "ר'", "זירא"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 24).take 10 = ["אינו", "נעשה", "בן", "סורר", "ומורה", "עד", "שיאכל", "בשר", "וישתה", "יין"]) ∧
    (rebellious true true = true ∧ rebellious false w = false ∧ rebellious m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 68).take 9 = ["כל", "הישן", "בבית", "המדרש", "תורתו", "נעשית", "לו", "קרעים", "קרעים"]) ∧
    (tornTorah true true = true ∧ tornTorah s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.MeatWineAndTornGarments
