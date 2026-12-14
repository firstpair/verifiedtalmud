import VerifiedTalmud.Catalog
/-! 17b:6–7. View 0 is the Rabbis, 1 Rabbi Eliezer (written as an abbreviation and not linked), 2 Rabbi Yehuda. The flags say the intention was phrased as eating something not normally eaten, such as drinking the blood, and that it was to leave the blood until the next day. The Rabbis validate the first, Rabbi Eliezer disqualifies it, and Rabbi Yehuda disqualifies even leaving the blood. The Rabbis validate even an intention phrased as eating, so all the more an intention to leave the blood; Rabbi Yehuda’s ruling therefore differs from theirs. -/
namespace Talmud.LeavingTheBloodUntilTomorrow
open Catalog

def paragraph6 : List String := ["דתניא", "השוחט", "את", "הזבח", "לשתות", "מדמו", "למחר", "להקטיר", "מבשרו", "למחר", "לאכול", "מאימוריו", "למחר", "כשר", "ור\"א", "פוסל", "להניח", "מדמו", "למחר", "רבי", "יהודה", "פוסל", "אמר", "ר\"א", "אף", "בזו", "ר\"א", "פוסל", "וחכמים", "מכשירין"]
def paragraph7 : List String := ["רבי", "יהודה", "אליבא", "דמאן", "אילימא", "אליבא", "דרבנן", "השתא", "ומה", "התם", "דקא", "מחשב", "בלשון", "אכילה", "מכשרי", "רבנן", "הכא", "לא", "כל", "שכן"]

def words : List String := paragraph6 ++ paragraph7
abbrev disqualifies (view : Nat) (eatingLanguage leaving : Bool) : Bool := if view = 0 then false else if view = 1 then eatingLanguage else eatingLanguage || leaving

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 19).take 3 = ["רבי", "יהודה", "פוסל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 6 = ["להניח", "מדמו", "למחר", "רבי", "יהודה", "פוסל"]) ∧
    (disqualifies 0 true false = false ∧ disqualifies 1 true false = true ∧ disqualifies 2 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 40).take 10 = ["דקא", "מחשב", "בלשון", "אכילה", "מכשרי", "רבנן", "הכא", "לא", "כל", "שכן"]) ∧
    (disqualifies 0 false true = false ∧ disqualifies 2 false true ≠ disqualifies 0 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeavingTheBloodUntilTomorrow
