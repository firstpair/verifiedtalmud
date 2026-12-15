import VerifiedTalmud.Catalog
/-! 27b:2–3. Yes: here Rabbi Yoshiya holds with Rabbi Akiva, who reads amplifications and limitations. The first flag is that the verse speaks of optional matters; the second that the method of amplification and limitation is used. If it spoke of a mitzva, nothing would remain for it to exclude; only of optional matters does it exclude a mitzva. The first flag is that the verse speaks of optional matters; the second that the method of amplification and limitation is used. -/
namespace Talmud.YoshiyaWithAkivaOnOptionalOaths
open Catalog

def paragraph2 : List String := ["אפי'", "תימא", "ר'", "יאשיה", "וסבר", "לה", "כר\"ע", "דדריש", "רבויי", "ומיעוטי", "(ואייתר", "ליה", "או", "לחלק)"]
def paragraph3 : List String := ["אי", "אמרת", "בשלמא", "בדבר", "הרשות", "כתיב", "ממעט", "דבר", "מצוה", "אלא", "אי", "אמרת", "בדבר", "מצוה", "כתיב", "ממאי", "קא", "ממעט:"]

def words : List String := paragraph2 ++ paragraph3
abbrev excludesMitzva (optionalMatter : Bool) (amplifyLimit : Bool) : Bool := optionalMatter && amplifyLimit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 2).take 2 = ["ר'", "יאשיה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 0).take 7 = ["אפי'", "תימא", "ר'", "יאשיה", "וסבר", "לה", "כר\"ע"]) ∧
    (excludesMitzva true true = true ∧ excludesMitzva o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 23).take 8 = ["אלא", "אי", "אמרת", "בדבר", "מצוה", "כתיב", "ממאי", "קא"]) ∧
    (excludesMitzva false a = false ∧ excludesMitzva true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.YoshiyaWithAkivaOnOptionalOaths
