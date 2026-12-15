import VerifiedTalmud.Catalog
/-! 113b:11–12. The first flag marks the woman’s side, the second willingness. The woman is divorced willing or not; the man divorces only willingly. The first flag marks his view, the second that the deaf-mute is the woman. For him a deaf-mute woman is not divorced either; for the Rabbis she is. -/
namespace Talmud.ManOnlyDivorcesWillingly
open Catalog

def paragraph11 : List String := ["ת\"ש", "מדקאמרו", "ליה", "אינו", "דומה", "האיש", "המגרש", "לאשה", "המתגרשת", "שהאשה", "יוצאת", "לרצונה", "ושלא", "לרצונה", "והאיש", "אינו", "מוציא", "אלא", "לרצונו", "ש\"מ", "איש", "קמיבעיא", "ליה", "אדרבה", "מדקא\"ל", "אף", "זו", "כיוצא", "בה", "ש\"מ", "אשה", "קמיבעיא", "ליה"]
def paragraph12 : List String := ["אלא", "'", "ר'", "יוחנן", "בן", "נורי", "לדבריהם", "קאמר", "להו", "לדידי", "כי", "היכי", "דאיש", "לא", "מצי", "מגרש", "אשה", "נמי", "לא", "מיגרשא", "אלא", "לדידכו", "מאי", "שנא", "אשה", "ומאי", "שנא", "איש", "אמרו", "ליה", "אינו", "דומה", "האיש", "המגרש", "לאשה", "המתגרשת:"]

def words : List String := paragraph11 ++ paragraph12
abbrev canDivorce (isWoman willing : Bool) : Bool := isWoman || willing
abbrev deafMuteDivorced (nuriView isWoman : Bool) : Bool := !nuriView && isWoman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 36).take 3 = ["יוחנן", "בן", "נורי"]) else
  false

theorem textualCase (w x : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 9).take 10 = ["שהאשה", "יוצאת", "לרצונה", "ושלא", "לרצונה", "והאיש", "אינו", "מוציא", "אלא", "לרצונו"]) ∧
    (canDivorce w x = true ↔ w = true ∨ x = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases x <;> decide

theorem consequence (n w : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 42).take 11 = ["לדידי", "כי", "היכי", "דאיש", "לא", "מצי", "מגרש", "אשה", "נמי", "לא", "מיגרשא"]) ∧
    (deafMuteDivorced n w = true ↔ n = false ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases w <;> decide

end Talmud.ManOnlyDivorcesWillingly
