import VerifiedTalmud.Catalog
/-! 29b:5–7. Model only explanations available before the next teaching, assuming dryness defeats beauty. The ownership argument here covers day one. The attribution to Yohanan in Shimon’s name starts a reply beyond the fragment. -/
namespace Talmud.TheUnexplainedSecondDayOfTheLulav
open Catalog

def paragraph5 : List String := ["גמ׳", "קא", "פסיק", "ותני", "לא", "שנא", "ביו\"ט", "ראשון", "ולא", "שנא", "ביום", "טוב", "שני"]
def paragraph6 : List String := ["בשלמא", "יבש", "הדר", "בעינן", "וליכא", "אלא", "גזול", "בשלמא", "יום", "טוב", "ראשון", "דכתיב", "(ויקרא", "כג,", "מ)", "לכם", "משלכם", "אלא", "ביום", "טוב", "שני", "אמאי", "לא"]
def paragraph7 : List String := ["א\"ר", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev accountedFor (first dry stolen : Bool) := dry || (first && stolen)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 1 = ["יוחנן"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 39).take 4 = ["רבי", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase (f s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 9 = ["לא", "שנא", "ביו\"ט", "ראשון", "ולא", "שנא", "ביום", "טוב", "שני"] ∧
     (words.drop 13).take 5 = ["בשלמא", "יבש", "הדר", "בעינן", "וליכא"]) ∧
    (accountedFor f true s = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

theorem consequence (f d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 8 = ["לכם", "משלכם", "אלא", "ביום", "טוב", "שני", "אמאי", "לא"] ∧
     (words.drop 36).take 7 = ["א\"ר", "יוחנן", "משום", "רבי", "שמעון", "בן", "יוחי"]) ∧
    (accountedFor f d true = false ↔ f = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

end Talmud.TheUnexplainedSecondDayOfTheLulav
