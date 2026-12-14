import VerifiedTalmud.Catalog
/-! 9a:7. The flags mark an examination and a slaughter. Rabbi Eliezer ben Antigonus, citing Rabbi Elazar son of Rabbi Yannai, rules it a tereifa, forbidden to eat. The catalog spells him אלעזר; the text has אליעזר. The flags mark an examination and the baraita’s view: unexamined, it is a carcass that imparts impurity by carrying. -/
namespace Talmud.UnexaminedSlaughterAndCarrying
open Catalog

def words : List String := ["לא", "בדק", "מאי", "ר'", "אליעזר", "בן", "אנטיגנוס", "משום", "רבי", "אלעזר", "בר'", "ינאי", "אמר", "טרפה", "ואסורה", "באכילה", "במתניתא", "תנא", "נבלה", "ומטמאה", "במשא"]

abbrev forbiddenToEat (examined slaughtered : Bool) := !examined || !slaughtered
abbrev impartsByCarrying (examined baraitaView : Bool) := !examined && baraitaView

def inPassage (p : Person) : Bool :=
  if p = «rebbi-eleazar-b-antigonos» then decide ((words.drop 4).take 3 = ["אליעזר", "בן", "אנטיגנוס"]) else
  if p = «rebbi-eleazar-b-rebbi-yannai» then decide ((words.drop 9).take 1 = ["אלעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rebbi-eleazar-b-antigonos» = true ∧
     inPassage «rebbi-eleazar-b-rebbi-yannai» = true ∧
     (words.drop 13).take 3 = ["טרפה", "ואסורה", "באכילה"]) ∧
    (forbiddenToEat false s = true ∧ forbiddenToEat true true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rebbi-eleazar-b-antigonos» = true ∧
     inPassage «rebbi-eleazar-b-rebbi-yannai» = true ∧
     (words.drop 18).take 3 = ["נבלה", "ומטמאה", "במשא"]) ∧
    (impartsByCarrying false true = true ∧ impartsByCarrying true b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.UnexaminedSlaughterAndCarrying
