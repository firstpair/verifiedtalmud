import VerifiedTalmud.Catalog
/-! 63b:14. Ami answers the agency question in the negative. The Boolean concerns return of the agency to the husband. No answer yet is recorded for Ḥiyya bar Abba. Distinguish deferral from either definite answer. -/
namespace Talmud.AmiRepliesWhileHiyyaDeliberates
open Catalog

def words : List String := ["שלחוה", "לקמיה", "דר'", "אמי", "שלח", "להו", "לא", "חזרה", "שליחות", "אצל", "הבעל", "ור'", "חייא", "בר", "אבא", "אמר", "נתיישב", "בדבר"]

abbrev response1236 (ami : Bool) : Option Bool := if ami then some false else none
abbrev panel1236 := [(«rabbi-ammi»,response1236 true),(«rabbi-chiyya-b-abba»,response1236 false)]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 2 = ["דר'", "אמי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 11).take 4 = ["ור'", "חייא", "בר", "אבא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 4).take 7 = ["שלח", "להו", "לא", "חזרה", "שליחות", "אצל", "הבעל"]) ∧
    (panel1236.head? = some («rabbi-ammi»,some false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 11).take 7 = ["ור'", "חייא", "בר", "אבא", "אמר", "נתיישב", "בדבר"]) ∧
    (panel1236[1]? = some («rabbi-chiyya-b-abba»,none) ∧ response1236 false ≠ some false ∧ response1236 false ≠ some true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AmiRepliesWhileHiyyaDeliberates
