import VerifiedTalmud.Catalog
/-! 6a:7–8. The first flag marks leaven deposited with the Jew, the second a room set aside for the gentile. Rav Pappa attaches it to the first clause: leaven deposited with him must be removed. The flags are as before. Rav Ashi attaches it to the last clause: if he set aside a room for the gentile, he need not remove it, since “in your houses” excludes what is not his. -/
namespace Talmud.GentilesLeavenInAJewsHouse
open Catalog

def paragraph7 : List String := ["מאי", "קאמר", "אמר", "רב", "פפא", "ארישא", "קאי", "והכי", "קאמר", "הפקידו", "אצלו", "זקוק", "לבער", "שנאמר", "לא", "ימצא"]
def paragraph8 : List String := ["רב", "אשי", "אמר", "לעולם", "אסיפא", "קאי", "והכי", "קאמר", "יחד", "לו", "בית", "אין", "זקוק", "לבער", "שנאמר", "לא", "ימצא", "בבתיכם", "והא", "לאו", "דידיה", "הוא", "דנכרי", "כי", "קא", "מעייל", "לביתא", "דנפשיה", "קא", "מעייל"]

def words : List String := paragraph7 ++ paragraph8
abbrev mustRemove (deposited ownRoom : Bool) : Bool := deposited && !ownRoom

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 4 = ["אמר", "רב", "פפא", "ארישא"]) else
  if p = «rav-ashi» then decide ((words.drop 16).take 4 = ["רב", "אשי", "אמר", "לעולם"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 9).take 7 = ["הפקידו", "אצלו", "זקוק", "לבער", "שנאמר", "לא", "ימצא"]) ∧
    (mustRemove true r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 24).take 6 = ["יחד", "לו", "בית", "אין", "זקוק", "לבער"]) ∧
    (mustRemove d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.GentilesLeavenInAJewsHouse
