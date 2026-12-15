import VerifiedTalmud.Catalog
/-! 72a:1–3. The first flag marks a north wind, the second a cloudy or south-wind day. Without the north wind they did not circumcise. On a cloudy day or one with a south wind one does not circumcise or let blood. -/
namespace Talmud.NoNorthWindNoCircumcision
open Catalog

def paragraph1 : List String := ["ואיבעית", "אימא", "משום", "דלא", "נשיב", "להו", "רוח", "צפונית", "דתניא", "כל", "אותן", "ארבעים", "שנה", "שהיו", "ישראל", "במדבר", "לא", "נשבה", "להם", "רוח", "צפונית"]
def paragraph2 : List String := ["מאי", "טעמא", "איבעית", "אימא", "משום", "דנזופים", "הוו", "ואי", "בעית", "אימא", "דלא", "נבדור", "ענני", "כבוד"]
def paragraph3 : List String := ["א\"ר", "פפא", "הלכך", "יומא", "דעיבא", "ויומא", "דשותא", "לא", "מהלינן", "ביה", "ולא", "מסוכרינן", "ביה", "והאידנא", "דדשו", "בה", "רבים", "(תהלים", "קטז,", "ו)", "שומר", "פתאים", "ה':"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev circumcise (northWind cloudy : Bool) : Bool := northWind && !cloudy

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 36).take 1 = ["פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 16).take 5 = ["לא", "נשבה", "להם", "רוח", "צפונית"]) ∧
    (circumcise false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 37).take 7 = ["הלכך", "יומא", "דעיבא", "ויומא", "דשותא", "לא", "מהלינן"]) ∧
    (circumcise n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NoNorthWindNoCircumcision
