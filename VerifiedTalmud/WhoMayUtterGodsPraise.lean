import VerifiedTalmud.Catalog
/-! 18a:9. Forbidden. Only who can declare all. -/
namespace Talmud.WhoMayUtterGodsPraise
open Catalog

def words : List String := ["מכאן", "ואילך", "אסור", "לספר", "בשבחו", "של", "הקב\"ה", "דא\"ר", "אלעזר", "מאי", "דכתיב", "(תהלים", "קו,", "ב)", "מי", "ימלל", "גבורות", "ה'", "ישמיע", "כל", "תהלתו", "למי", "נאה", "למלל", "גבורות", "ה'", "למי", "שיכול", "להשמיע", "כל", "תהלתו"]

abbrev praise4604 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 7).take 2 = ["דא\"ר", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 7 = ["מכאן", "ואילך", "אסור", "לספר", "בשבחו", "של", "הקב\"ה"]) ∧
    (praise4604 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 26).take 5 = ["למי", "שיכול", "להשמיע", "כל", "תהלתו"]) ∧
    (praise4604 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoMayUtterGodsPraise
