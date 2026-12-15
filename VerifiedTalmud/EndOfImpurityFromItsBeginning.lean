import VerifiedTalmud.Catalog
/-! 3a:9–11. The flags mark Rabbi Shimon’s view, a person presumed pure, and the public domain. He learns the end of impurity from its beginning: a doubt in the public domain is pure. At the beginning of impurity the man is presumed pure; at its end he is presumed impure, and a doubt does not remove the presumption. Rabbi Shimon of this baraita is Rabbi Shimon bar Yoḥai. -/
namespace Talmud.EndOfImpurityFromItsBeginning
open Catalog

def paragraph9 : List String := ["ואי", "בעית", "אימא", "היינו", "טעמא", "דרבי", "שמעון", "גמר", "סוף", "טומאה", "מתחלת", "טומאה"]
def paragraph10 : List String := ["מה", "תחלת", "טומאה", "ספק", "נגע", "ספק", "לא", "נגע", "ברה\"ר", "טהור", "אף", "סוף", "טומאה", "ספק", "טבל", "ספק", "לא", "טבל", "ברה\"ר", "טהור"]
def paragraph11 : List String := ["ורבנן", "הכי", "השתא", "התם", "גברא", "בחזקת", "טהרה", "קאי", "מספקא", "לא", "מחתינן", "ליה", "לטומאה", "הכא", "גברא", "בחזקת", "טומאה", "קאי", "מספקא", "לא", "מפקינן", "ליה", "מטומאתו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev rulesPure (shimonView presumedPure inPublic : Bool) : Bool := inPublic && (shimonView || presumedPure)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 5).take 2 = ["דרבי", "שמעון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 22).take 8 = ["אף", "סוף", "טומאה", "ספק", "טבל", "ספק", "לא", "טבל"]) ∧
    (rulesPure true p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 45).take 5 = ["הכא", "גברא", "בחזקת", "טומאה", "קאי"]) ∧
    (rulesPure false false true = false ∧ rulesPure false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EndOfImpurityFromItsBeginning
