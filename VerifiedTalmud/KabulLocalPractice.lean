import VerifiedTalmud.Catalog
/-! 51a:3. Compare the general permission with behavior respecting the local restriction cited in the challenge to Rav Hisda. Under the local restriction, identical outward conduct is compatible with either underlying status. -/
namespace Talmud.KabulLocalPractice
open Catalog

def words : List String := ["גופא", "דברים", "המותרין", "ואחרים", "נהגו", "בהן", "איסור", "אי", "אתה", "רשאי", "להתירן", "בפניהן", "אמר", "רב", "חסדא", "בכותאי", "עסקינן", "וכ\"ע", "לא", "והתניא", "רוחצין", "שני", "אחין", "כאחד", "ואין", "רוחצין", "שני", "אחין", "בכבול", "ומעשה", "ביהודה", "והלל", "בניו", "של", "רבן", "גמליאל", "שרחצו", "שניהם", "כאחד", "בכבול", "ולעזה", "עליהן", "כל", "המדינה", "אמרו", "מימינו", "לא", "ראינו", "כך", "ונשמט", "הלל", "ויצא", "לבית", "החיצון", "ולא", "רצה", "לומר", "להן", "מותרין", "אתם"]

abbrev practice (permitted localRestriction : Bool) := permitted && !localRestriction

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 14).take 1 = ["חסדא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 12).take 5 = ["אמר", "רב", "חסדא", "בכותאי", "עסקינן"] ∧
     (words.drop 20).take 9 = ["רוחצין", "שני", "אחין", "כאחד", "ואין", "רוחצין", "שני", "אחין", "בכבול"]) ∧
    (practice true r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 49).take 5 = ["ונשמט", "הלל", "ויצא", "לבית", "החיצון"]) ∧
    (practice p true = practice (!p) true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.KabulLocalPractice
