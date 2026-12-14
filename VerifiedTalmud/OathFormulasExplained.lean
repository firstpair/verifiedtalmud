import VerifiedTalmud.Catalog
/-! 35a:23–25. Rav Yehuda explained each term by its use in the Torah. Abaye objects from the term for chaining, which the Torah does not use, and so explains every term as said with an oath. Count adjuring, commanding, binding and chaining as one formula each. -/
namespace Talmud.OathFormulasExplained
open Catalog

def paragraph23 : List String := ["גמ׳", "משביעני", "עליכם", "מאי", "קאמר", "אמר", "רב", "יהודה", "הכי", "קאמר", "משביע", "אני", "עליכם", "בשבועה", "האמורה", "בתורה", "מצוה", "אני", "עליכם", "בצוואה", "האמורה", "בתורה", "אוסרכם", "אני", "באיסור", "האמור", "בתורה"]
def paragraph24 : List String := ["אמר", "ליה", "אביי", "אלא", "הא", "דתני", "רבי", "חייא", "כובלכם", "אני", "הרי", "אלו", "חייבין", "כובל", "באורייתא", "מי", "כתיב"]
def paragraph25 : List String := ["אלא", "אמר", "אביי", "ה\"ק", "משביע", "אני", "עליכם", "בשבועה", "מצוה", "אני", "עליכם", "בשבועה", "אוסרכם", "אני", "בשבועה", "כובלכם", "אני", "בשבועה:"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev bindsWitnesses (writtenInTorah meantAsOath : Bool) := writtenInTorah || meantAsOath

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 5).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «abaye» then decide ((words.drop 27).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 33).take 2 = ["רבי", "חייא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 40).take 4 = ["כובל", "באורייתא", "מי", "כתיב"]) ∧
    (bindsWitnesses false o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 48).take 14 = ["משביע", "אני", "עליכם", "בשבועה", "מצוה", "אני", "עליכם", "בשבועה", "אוסרכם", "אני", "בשבועה", "כובלכם", "אני", "בשבועה:"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OathFormulasExplained
