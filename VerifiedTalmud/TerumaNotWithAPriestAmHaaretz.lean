import VerifiedTalmud.Catalog
/-! 61b:2–3. The first flag marks a priest, the second that he is suspected of eating teruma in impurity; together that is a Torah-level prohibition. The first flag marks a priest, the second an am ha’aretz. A priest who is an am ha’aretz treats it lightly. -/
namespace Talmud.TerumaNotWithAPriestAmHaaretz
open Catalog

def paragraph2 : List String := ["אמר", "אביי", "התם", "בכהן", "החשוד", "לאכול", "תרומה", "בטומאה", "עסקינן", "דהוה", "ליה", "טומאה", "דאורייתא"]
def paragraph3 : List String := ["אי", "הכי", "מפקידין", "ורמינהו", "מפקידין", "תרומה", "אצל", "ישראל", "עם", "הארץ", "ולא", "אצל", "כהן", "ע\"ה", "מפני", "שלבו", "גס", "בה"]

def words : List String := paragraph2 ++ paragraph3
abbrev torahLevel (priest suspectedOfTeruma : Bool) : Bool := priest && suspectedOfTeruma
abbrev mayDeposit (priest amHaaretz : Bool) : Bool := !(priest && amHaaretz)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (p s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 3).take 5 = ["בכהן", "החשוד", "לאכול", "תרומה", "בטומאה"]) ∧
    (torahLevel p s = true ↔ p = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases s <;> decide

theorem consequence (p a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 17).take 10 = ["מפקידין", "תרומה", "אצל", "ישראל", "עם", "הארץ", "ולא", "אצל", "כהן", "ע\"ה"]) ∧
    (mayDeposit p a = false ↔ p = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

end Talmud.TerumaNotWithAPriestAmHaaretz
