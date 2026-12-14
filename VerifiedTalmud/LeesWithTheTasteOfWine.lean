import VerifiedTalmud.Catalog
/-! 97a:2–3. Yes: the dispute at the exact measure shows the strength of Rabbi Yehuda, who obligates even there. On this reading the Rabbis exempt even when more than the measure is found (disputeBeyond). Rav Ḥiyya bar Avin answered Rav Naḥman bar Yitzḥak: no, merely sourness. The flag marks lees. -/
namespace Talmud.LeesWithTheTasteOfWine
open Catalog

def paragraph2 : List String := ["הוא", "הדין", "דאפילו", "ביותר", "מכדי", "מדתו", "פליגי", "והאי", "דקא", "מיפלגי", "בכדי", "מדתו", "להודיעך", "כחו", "דר'", "יהודה"]
def paragraph3 : List String := ["בעא", "מיניה", "רב", "נחמן", "בר", "יצחק", "מרב", "חייא", "בר", "אבין", "שמרים", "שיש", "בהן", "טעם", "יין", "מהו", "אמר", "ליה", "מי", "סברת", "חמרא", "הוא", "קיוהא", "בעלמא", "הוא"]

def words : List String := paragraph2 ++ paragraph3
abbrev disputeBeyond : Bool := true
abbrev liable (judah : Bool) (found : Nat) (measured : Nat) : Bool := judah || (decide (found > measured) && !disputeBeyond)
abbrev isWine (lees : Bool) : Bool := !lees

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 3 = ["כחו", "דר'", "יהודה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 18).take 4 = ["רב", "נחמן", "בר", "יצחק"]) else
  if p = «rav-hiyya-b-avin» then decide ((words.drop 22).take 4 = ["מרב", "חייא", "בר", "אבין"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 0).take 7 = ["הוא", "הדין", "דאפילו", "ביותר", "מכדי", "מדתו", "פליגי"]) ∧
    (liable true 3 3 = true ∧ liable false 3 3 = false ∧ liable false 4 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     inPassage «rav-hiyya-b-avin» = true ∧
     (words.drop 34).take 7 = ["מי", "סברת", "חמרא", "הוא", "קיוהא", "בעלמא", "הוא"]) ∧
    (isWine true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeesWithTheTasteOfWine
