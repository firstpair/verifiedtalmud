import VerifiedTalmud.Catalog
/-! 95b:21–22. The flags mark intent to fulfil the mitzva and the view that mitzvot require intent. For the first tanna one fulfils only with intent. With the same flags: Rabban Gamliel (of Yavneh, the mishna’s tanna) holds that a mitzva needs no intent, so one fulfils it even without intent. -/
namespace Talmud.RabbanGamlielNoIntentForTefillin
open Catalog

def paragraph21 : List String := ["ואיבעית", "אימא", "דכ\"ע", "שבת", "זמן", "תפילין", "הוא", "והכא", "במצות", "צריכות", "כוונה", "קמיפלגי", "ת\"ק", "סבר", "לצאת", "בעי", "כוונה"]
def paragraph22 : List String := ["ורבן", "גמליאל", "סבר", "לא", "בעי", "כוונה"]

def words : List String := paragraph21 ++ paragraph22
abbrev fulfils (intent requiresIntent : Bool) := intent || !requiresIntent

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 17).take 2 = ["ורבן", "גמליאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 12).take 5 = ["ת\"ק", "סבר", "לצאת", "בעי", "כוונה"]) ∧
    (fulfils false true = false ∧ fulfils true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 17).take 6 = ["ורבן", "גמליאל", "סבר", "לא", "בעי", "כוונה"]) ∧
    (fulfils i false = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RabbanGamlielNoIntentForTefillin
