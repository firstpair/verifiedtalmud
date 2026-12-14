import VerifiedTalmud.Catalog
/-! 132a:6–7. The first flag marks a mitzva described as a sign, the second circumcision itself. Rabbi Elazar derives the overriding of Shabbat from the shared word sign, which would extend it to every mitzva called a sign. He is the Amora Rabbi Elazar ben Pedat. The first flag marks that an analogy makes a mitzva override Shabbat, the second that it actually does. Phylacteries are called a sign yet do not override Shabbat, so the analogy proves too much. -/
namespace Talmud.SignAnalogyAndPhylacteries
open Catalog

def paragraph6 : List String := ["אלא", "אמר", "רבי", "אלעזר", "אתיא", "אות", "אות"]
def paragraph7 : List String := ["אלא", "מעתה", "תפילין", "דכתיב", "בהן", "אות", "לידחי", "שבת"]

def words : List String := paragraph6 ++ paragraph7
abbrev overridesByAnalogy (hasSign isCircumcision : Bool) := isCircumcision || hasSign
abbrev rejected (claims actual : Bool) := claims && !actual

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 4).take 3 = ["אתיא", "אות", "אות"]) ∧
    (overridesByAnalogy false true = true ∧ overridesByAnalogy false false = false ∧ overridesByAnalogy true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 7).take 8 = ["אלא", "מעתה", "תפילין", "דכתיב", "בהן", "אות", "לידחי", "שבת"]) ∧
    (rejected (overridesByAnalogy true false) false = true ∧ rejected (overridesByAnalogy false true) true = false ∧ rejected false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SignAnalogyAndPhylacteries
