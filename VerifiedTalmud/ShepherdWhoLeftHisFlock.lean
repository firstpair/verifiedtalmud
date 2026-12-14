import VerifiedTalmud.Catalog
/-! 93b:3–4. The flags mark that the guard is a town watchman and that he promised extra watching. Abaye answers that Jacob was no town watchman: he promised Laban extra watching, like a town watchman. The flags mark that he could have saved the animals and that he left the flock. The court does not assume that his presence would have saved them; it assesses whether he could have saved them. -/
namespace Talmud.ShepherdWhoLeftHisFlock
open Catalog

def paragraph3 : List String := ["איתיביה", "עד", "מתי", "שומר", "שכר", "חייב", "לשמור", "עד", "כדי", "(בראשית", "לא,", "מ)", "הייתי", "ביום", "אכלני", "חורב", "וקרח", "בלילה", "א\"ל", "התם", "נמי", "בחזני", "מתא", "אמר", "ליה", "אטו", "יעקב", "אבינו", "חזן", "מתא", "הוה", "דאמר", "ליה", "ללבן", "נטרי", "לך", "נטירותא", "יתירתא", "כחזני", "מתא"]
def paragraph4 : List String := ["איתיביה", "רועה", "שהיה", "רועה", "והניח", "עדרו", "ובא", "לעיר", "בא", "זאב", "וטרף", "ובא", "ארי", "ודרס", "אין", "אומדים", "אילו", "היה", "שם", "היה", "מציל", "אלא", "אומדין", "אותו", "אם", "יכול", "להציל", "חייב", "ואם", "לאו", "פטור"]

def words : List String := paragraph3 ++ paragraph4
abbrev extraGuard (townWatchman promised : Bool) : Bool := townWatchman || promised
abbrev shepherdLiable (couldSave leftFlock : Bool) : Bool := leftFlock && couldSave

def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((words.drop 25).take 3 = ["אטו", "יעקב", "אבינו"]) else
  if p = «laban» then decide ((words.drop 31).take 3 = ["דאמר", "ליה", "ללבן"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «jacob» = true ∧
     inPassage «laban» = true ∧
     (words.drop 34).take 6 = ["נטרי", "לך", "נטירותא", "יתירתא", "כחזני", "מתא"]) ∧
    (extraGuard w true = true ∧ extraGuard false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (l : Bool) :
    (inPassage «jacob» = true ∧
     inPassage «laban» = true ∧
     (words.drop 64).take 7 = ["אם", "יכול", "להציל", "חייב", "ואם", "לאו", "פטור"]) ∧
    (shepherdLiable true true = true ∧ shepherdLiable false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ShepherdWhoLeftHisFlock
