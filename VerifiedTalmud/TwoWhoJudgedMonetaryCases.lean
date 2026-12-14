import VerifiedTalmud.Catalog
/-! 2b:6–9. Count the judges: a court needs three, so two do not suffice according to all. Because of Rabbi Ḥanina: lest borrowers lock the door before lenders. The first flag marks mixed passages, the second Rabbi Ḥanina’s leniency. -/
namespace Talmud.TwoWhoJudgedMonetaryCases
open Catalog

def paragraph6 : List String := ["ולמאי", "אילימא", "דלא", "בעינן", "שלשה", "והאמר", "רבי", "אבהו", "שנים", "שדנו", "דיני", "ממונות", "לדברי", "הכל", "אין", "דיניהם", "דין"]
def paragraph7 : List String := ["אלא", "דלא", "בעינן", "מומחין"]
def paragraph8 : List String := ["מאי", "קסבר", "אי", "קסבר", "עירוב", "פרשיות", "כתוב", "כאן", "ליבעי", "נמי", "מומחין", "ואי", "קסבר", "אין", "עירוב", "פרשיות", "כתוב", "כאן", "שלשה", "למה", "לי"]
def paragraph9 : List String := ["לעולם", "קסבר", "עירוב", "פרשיות", "כתוב", "כאן", "ובדין", "הוא", "דליבעי", "נמי", "מומחין", "והאי", "דלא", "בעינן", "מומחין", "משום", "דרבי", "חנינא", "דאמר", "רבי", "חנינא", "דבר", "תורה", "אחד", "דיני", "ממונות", "ואחד", "דיני", "נפשות", "בדרישה", "ובחקירה"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
abbrev validCourt (judges : Nat) : Prop := 3 ≤ judges
abbrev needsExperts (mixedPassages chaninaLeniency : Bool) := mixedPassages && !chaninaLeniency

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 5).take 3 = ["והאמר", "רבי", "אבהו"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 57).take 3 = ["משום", "דרבי", "חנינא"]) else
  false

theorem textualCase (j : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 8).take 9 = ["שנים", "שדנו", "דיני", "ממונות", "לדברי", "הכל", "אין", "דיניהם", "דין"]) ∧
    (j = 2 → ¬ validCourt j) := by
  refine ⟨by decide, ?_⟩
  unfold validCourt
  omega

theorem consequence (m : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 53).take 7 = ["והאי", "דלא", "בעינן", "מומחין", "משום", "דרבי", "חנינא"]) ∧
    (needsExperts m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoWhoJudgedMonetaryCases
