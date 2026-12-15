import VerifiedTalmud.Catalog
/-! 25b:18–19. The first flag marks Rabbi Eliezer’s view, the second the impurity of what is eaten. He holds the frontplate effects acceptance for it. The first flag marks that the ruling was heard for the lenient case, the second that it is applied to the stringent one. A ruling about lenient teruma does not show the stringent sacrificial case. -/
namespace Talmud.EliezerOnTheFrontplateAndTeruma
open Catalog

def paragraph18 : List String := ["אימר", "דשמעת", "ליה", "לר'", "אליעזר", "דמרצה", "ציץ", "על", "אכילות", "דלא", "קניס", "מי", "שמעת", "ליה", "אין", "כי", "היכי", "דשמעת", "ליה", "לר'", "יוסי", "שמעת", "ליה", "לרבי", "אליעזר", "דתניא", "רבי", "אליעזר", "אומר", "בין", "בשוגג", "בין", "במזיד", "תרומתו", "תרומה"]
def paragraph19 : List String := ["אימר", "דשמעת", "ליה", "לרבי", "אליעזר", "בתרומה", "דקילא", "בקדשים", "דחמירי", "מי", "שמעת", "ליה", "א\"כ", "הא", "אמאן", "תרמייה"]

def words : List String := paragraph18 ++ paragraph19
abbrev covers (eliezer eating : Bool) : Bool := eliezer && eating
abbrev inferable (heardLenient forStringent : Bool) : Bool := heardLenient && !forStringent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 26).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (e a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 5).take 4 = ["דמרצה", "ציץ", "על", "אכילות"]) ∧
    (covers e a = true ↔ e = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem consequence (h s : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 40).take 4 = ["בתרומה", "דקילא", "בקדשים", "דחמירי"]) ∧
    (inferable h s = true ↔ h = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.EliezerOnTheFrontplateAndTeruma
