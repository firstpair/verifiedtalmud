import VerifiedTalmud.Catalog
/-! 45a:15–16. Two shins and one thigh. The usual number of 248 bones is assumed from the common tradition; the paragraph names only the lacking body of 200 and the body with 281. The count is a majority of the usual and the lacking body but not of the larger one, so the rule follows most people. The Ravina who puts the question to Rava is not linked. -/
namespace Talmud.MajorityOfTheBones
open Catalog

def paragraph15 : List String := ["תנן", "התם", "רוב", "בנינו", "ורוב", "מנינו", "של", "מת", "אע\"פ", "שאין", "בו", "רובע", "טמאין", "ת\"ר", "איזהו", "רוב", "בנינו", "שני", "שוקיים", "וירך", "אחד", "הואיל", "ורוב", "גובהו", "בגדול", "איזהו", "רוב", "מנינו", "קכ\"ה"]
def paragraph16 : List String := ["א\"ל", "רבינא", "לרבא", "תנא", "מניינא", "אתא", "לאשמועינן", "קמ\"ל", "כדתניא", "חסר", "שאין", "בו", "אלא", "מאתים", "ויתר", "שיש", "בו", "מאתים", "ושמונים", "וא'", "כולן", "עולין", "למנין", "קכ\"ה", "זיל", "בתר", "רובא", "דאינשי"]

def words : List String := paragraph15 ++ paragraph16


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 30).take 2 = ["רבינא", "לרבא"]) else
  false

theorem textualCase (shins thigh : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 17).take 4 = ["שני", "שוקיים", "וירך", "אחד"]) ∧
    (shins = 2 → thigh = 1 → shins + thigh = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (lacking extra usual : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 46).take 2 = ["מאתים", "ושמונים"]) ∧
    (lacking = 200 → extra = 281 → usual = 248 → 2 * 125 > usual ∧ 2 * 125 > lacking ∧ 2 * 125 < extra) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.MajorityOfTheBones
