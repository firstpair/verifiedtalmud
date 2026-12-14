import VerifiedTalmud.Catalog
/-! 59a:7. The first flag marks a konam vow, the second a designation of teruma. Rabbi Natan: one who vows is as if he built a private altar, and one who fulfills it as if he burned an offering on it; so a vow is better dissolved. Rabbi Natan is identified with the Tanna Rabbi Natan the Babylonian. No such reason applies to teruma, so the Gemara distinguishes it from konamot. -/
namespace Talmud.VowAsBuildingABama
open Catalog

def words : List String := ["אלא", "אימא", "בשלמא", "קונמות", "מצוה", "לאיתשולי", "עליהן", "משום", "דרבי", "נתן", "דאמר", "רבי", "נתן", "כל", "הנודר", "כאילו", "בנה", "במה", "והמקיימו", "כאילו", "מקטיר", "עליה", "תרומה", "מאי", "מצוה", "לאיתשולי", "עלה"]

abbrev mitzvaToDissolve (konam teruma : Bool) := konam && !teruma

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 10).take 4 = ["דאמר", "רבי", "נתן", "כל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 13).take 5 = ["כל", "הנודר", "כאילו", "בנה", "במה"]) ∧
    (mitzvaToDissolve true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 22).take 5 = ["תרומה", "מאי", "מצוה", "לאיתשולי", "עלה"]) ∧
    (mitzvaToDissolve k true = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.VowAsBuildingABama
