import VerifiedTalmud.Catalog
/-! 12b:6. A true flag is the lashing and a false flag the requirement of a bill of divorce. The reply sent to Rav Aḥa bar Huna combines two authorities. The text here omits the second title in his patronymic. -/
namespace Talmud.MyrtleBetrothalRuling
open Catalog

def words : List String := ["ההוא", "גברא", "דאקדיש", "בשוטיתא", "דאסא", "בשוקא", "שלחה", "רב", "אחא", "בר", "הונא", "לקמיה", "דרב", "יוסף", "כה\"ג", "מאי", "שלח", "ליה", "נגדיה", "כרב", "ואצטריך", "גיטא", "כשמואל"]

abbrev follows (lash : Bool) : Person := if lash then «rav» else «shmuel-(amora)»

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-huna» then decide ((words.drop 8).take 3 = ["אחא", "בר", "הונא"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 13).take 1 = ["יוסף"]) else
  if p = «rav» then decide ((words.drop 19).take 1 = ["כרב"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 22).take 1 = ["כשמואל"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 5 = ["נגדיה", "כרב", "ואצטריך", "גיטא", "כשמואל"]) ∧
    (follows true = «rav» ∧ follows false = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 4 = ["דאקדיש", "בשוטיתא", "דאסא", "בשוקא"]) ∧
    (follows a = follows b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.MyrtleBetrothalRuling
