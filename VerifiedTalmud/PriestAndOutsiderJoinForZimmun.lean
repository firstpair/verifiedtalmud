import VerifiedTalmud.Catalog
/-! 4a:5–6. The flags mark a priest and teruma. Priests eat teruma or sacrificial food while a non-priest eats ordinary food, which he could not share with them. The flags mark that the priest could eat the non-priest’s food and that the non-priest could eat the priest’s food. Although the non-priest cannot eat with the priest, the priest can eat with him, and one direction suffices. -/
namespace Talmud.PriestAndOutsiderJoinForZimmun
open Catalog

def paragraph5 : List String := ["הכל", "מצטרפין", "לזימון", "כהנים", "לוים", "וישראלים", "פשיטא", "לא", "צריכא", "דקאכלי", "כהנים", "תרומה", "או", "קדשים", "וזר", "קאכיל", "חולין"]
def paragraph6 : List String := ["סד\"א", "הואיל", "ואי", "בעי", "זר", "למיכל", "בהדי", "כהן", "לא", "מצי", "אכיל", "אימא", "לא", "ליצטרף", "קמ\"ל", "נהי", "דזר", "בהדי", "כהן", "לא", "מצי", "אכיל", "כהן", "בהדי", "זר", "מצי", "אכיל"]

def words : List String := paragraph5 ++ paragraph6
abbrev mayEatTeruma (priest teruma : Bool) := !teruma || priest
abbrev joinForZimmun (priestEatsOutsidersFood outsiderEatsPriestsFood : Bool) := priestEatsOutsidersFood || outsiderEatsPriestsFood

theorem textualCase (p t : Bool) :
    ((words.drop 9).take 8 = ["דקאכלי", "כהנים", "תרומה", "או", "קדשים", "וזר", "קאכיל", "חולין"]) ∧
    (mayEatTeruma false true = false ∧ mayEatTeruma true t = true ∧ mayEatTeruma p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

theorem consequence (p : Bool) :
    ((words.drop 39).take 5 = ["כהן", "בהדי", "זר", "מצי", "אכיל"]) ∧
    (joinForZimmun true false = true ∧ joinForZimmun false false = false ∧ joinForZimmun p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PriestAndOutsiderJoinForZimmun
