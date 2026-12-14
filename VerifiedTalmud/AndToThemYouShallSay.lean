import VerifiedTalmud.Catalog
/-! 107a:3–4. The flags mark what the verse writes and that it is spelled with ayin. The verse writes “to them” with alef, not “about them” with ayin. The Amora who offers the first reading is plain Rav Kahana, left unnamed. The flags are as before. Rava instead cites the school of Rabbi Yishmael: “and to them” joins the passages, so a rule stated in one applies to the other. -/
namespace Talmud.AndToThemYouShallSay
open Catalog

def paragraph3 : List String := ["אמר", "רב", "כהנא", "אמר", "קרא", "ואליהם", "תאמר", "על", "הסמוכין", "תאמר"]
def paragraph4 : List String := ["מתקיף", "לה", "רבא", "מי", "כתיב", "ועליהם", "ואליהם", "כתיב", "אלא", "כדתנא", "דבי", "ר'", "ישמעאל", "ואליהם", "תאמר", "לערב", "פרשיות"]

def words : List String := paragraph3 ++ paragraph4
abbrev readsAbout (written : Bool) (vavAyin : Bool) : Bool := written && vavAyin

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 3 = ["מתקיף", "לה", "רבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 5 = ["מי", "כתיב", "ועליהם", "ואליהם", "כתיב"]) ∧
    (readsAbout true false = false ∧ readsAbout w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 23).take 4 = ["ואליהם", "תאמר", "לערב", "פרשיות"]) ∧
    (readsAbout w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AndToThemYouShallSay
