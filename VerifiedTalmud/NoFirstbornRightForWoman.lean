import VerifiedTalmud.Catalog
/-! 52a:1–3. Not. Not woman. -/
namespace Talmud.NoFirstbornRightForWoman
open Catalog

def paragraph1 : List String := ["ולא", "האשה", "בכתובתה", "ולא", "הבנות", "במזונותיהן", "ולא", "את", "היבם", "וכולם", "אין", "נוטלין", "בשבח", "ולא", "בראוי", "כבמוחזק:"]
def paragraph2 : List String := ["גמ׳", "מ\"ט", "אמר", "קרא", "(דברים", "כא,", "יז)", "ולו", "משפט", "הבכורה", "משפט", "הבכורה", "לאיש", "ואין", "משפט", "הבכורה", "לאשה"]
def paragraph3 : List String := ["ואינו", "נוטל", "בשבח", "דכתיב", "(דברים", "כא,", "יז)", "בכל", "אשר", "ימצא", "לו", "ולא", "בראוי", "כבמוחזק", "דכתיב", "בכל", "אשר", "ימצא", "לו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev woman5534 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 3 = ["ולא", "האשה", "בכתובתה"]) ∧
    (woman5534 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 4 = ["ואין", "משפט", "הבכורה", "לאשה"]) ∧
    (woman5534 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoFirstbornRightForWoman
