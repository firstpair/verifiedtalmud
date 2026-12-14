import VerifiedTalmud.Catalog
/-! 22b:10–11. The flags record a blessing before and a blessing after the reading. The flags record a stone floor and the Temple. -/
namespace Talmud.RavDidNotFallOnFace
open Catalog

def paragraph10 : List String := ["גופא", "רב", "איקלע", "לבבל", "בתענית", "צבור", "קם", "קרא", "בספרא", "פתח", "בריך", "חתם", "ולא", "בריך", "נפול", "כולי", "עלמא", "אאנפייהו", "ורב", "לא", "נפל", "על", "אנפיה", "מ\"ט", "רב", "לא", "נפיל", "על", "אפיה"]
def paragraph11 : List String := ["רצפה", "של", "אבנים", "היתה", "ותניא", "(ויקרא", "כו,", "א)", "ואבן", "משכית", "לא", "תתנו", "בארצכם", "להשתחות", "עליה", "עליה", "אי", "אתה", "משתחוה", "בארצכם", "אבל", "אתה", "משתחוה", "על", "אבנים", "של", "בית", "המקדש", "כדעולא", "דאמר", "עולא", "לא", "אסרה", "תורה", "אלא", "רצפה", "של", "אבנים", "בלבד"]

def words : List String := paragraph10 ++ paragraph11
abbrev blessed (opening closing : Bool) := opening && !closing
abbrev mayProstrate (stoneFloor temple : Bool) := !stoneFloor || temple

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 3 = ["רב", "איקלע", "לבבל"]) else
  false

theorem textualCase (o c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 9).take 5 = ["פתח", "בריך", "חתם", "ולא", "בריך"]) ∧
    (blessed o c = true ↔ o = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 29).take 4 = ["רצפה", "של", "אבנים", "היתה"] ∧
     (words.drop 45).take 4 = ["אי", "אתה", "משתחוה", "בארצכם"]) ∧
    (mayProstrate true t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.RavDidNotFallOnFace
