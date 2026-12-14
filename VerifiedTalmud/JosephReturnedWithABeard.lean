import VerifiedTalmud.Catalog
/-! 88a:13–14. The flags say whether the man was bearded when he left and when he returned. Rav Ḥisda explains that Joseph left without a full beard and returned with one, so his brothers did not recognize him; recognition fails whenever the two states differ. The numbers count witnesses that the husband died and witnesses that he is alive. Two against two leaves the matter contested, unlike one witness against two. -/
namespace Talmud.JosephReturnedWithABeard
open Catalog

def paragraph13 : List String := ["אי", "דלא", "ידעינן", "ליה", "בעד", "אחד", "אמאי", "תצא", "לא", "צריכא", "דאתו", "בי", "תרי", "ואמרי", "אנן", "הוינן", "בהדיה", "מכי", "נפק", "ועד", "השתא", "ואתון", "הוא", "דלא", "ידעיתו", "ליה", "דכתיב", "(בראשית", "מב,", "ח)", "ויכר", "יוסף", "את", "אחיו", "והם", "לא", "הכירוהו", "ואמר", "רב", "חסדא", "מלמד", "שיצא", "בלא", "חתימת", "זקן", "ובא", "בחתימת", "זקן"]
def paragraph14 : List String := ["סוף", "סוף", "תרי", "ותרי", "נינהו"]

def words : List String := paragraph13 ++ paragraph14
abbrev recognized (beardedAtDeparture beardedAtReturn : Bool) := beardedAtDeparture == beardedAtReturn
abbrev contested (forDeath forLife : Nat) : Bool := decide (forDeath ≥ 2) && forDeath == forLife

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 37).take 8 = ["ואמר", "רב", "חסדא", "מלמד", "שיצא", "בלא", "חתימת", "זקן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 30).take 7 = ["ויכר", "יוסף", "את", "אחיו", "והם", "לא", "הכירוהו"]) ∧
    (recognized false true = false ∧ (recognized a b = true ↔ a = b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 48).take 5 = ["סוף", "סוף", "תרי", "ותרי", "נינהו"]) ∧
    (contested 2 2 = true ∧ contested 1 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JosephReturnedWithABeard
