import VerifiedTalmud.Catalog
/-! 163b:6–8. For the one-line document, only authentication of the upper witnesses counts. Vary verification of the lower signatures. Test only the stated sufficient case. Mixed surfaces fall outside this test. -/
namespace Talmud.UpperSignaturesAndErasedParchment
open Catalog

def paragraph6 : List String := ["וליחוש", "דלמא", "כתב", "הוא", "ועדיו", "בשיטה", "אחת", "ואמר", "אנא", "לרבות", "בעדים", "הוא", "דעבדי"]
def paragraph7 : List String := ["קסבר", "כל", "כי", "האי", "גוונא", "אין", "מקיימין", "אותו", "מן", "העדים", "שלמטה", "אלא", "מן", "העדים", "שלמעלה"]
def paragraph8 : List String := ["גופא", "אמר", "רב", "שטר", "הבא", "הוא", "ועדיו", "על", "המחק", "כשר"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev authenticate (sameLine _lower : Bool) := sameLine
abbrev bothErased (text witnesses : Bool) := text && witnesses

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 30).take 1 = ["רב"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 18).take 10 = ["אין", "מקיימין", "אותו", "מן", "העדים", "שלמטה", "אלא", "מן", "העדים", "שלמעלה"]) ∧
    (authenticate u true = u ∧ authenticate u false = u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (t w : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 29).take 9 = ["אמר", "רב", "שטר", "הבא", "הוא", "ועדיו", "על", "המחק", "כשר"]) ∧
    (bothErased t w = true ↔ t = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases w <;> decide

end Talmud.UpperSignaturesAndErasedParchment
