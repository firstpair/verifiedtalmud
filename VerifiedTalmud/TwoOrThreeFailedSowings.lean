import VerifiedTalmud.Catalog
/-! 106b:3–4. Rabbi Yehuda HaNasi fixes a presumption after two occurrences; the other view, abbreviated in the text, after three. The second flag marks that the sowing season has not ended; Rav Pappa then says how long it lasts. -/
namespace Talmud.TwoOrThreeFailedSowings
open Catalog

def paragraph3 : List String := ["הא", "כרבי", "דאמר", "בתרי", "זימני", "הוי", "חזקה", "הא", "כרשב\"ג", "דאמר", "בתלת", "זימני", "הוי", "חזקה"]
def paragraph4 : List String := ["אמר", "ריש", "לקיש", "לא", "שנו", "אלא", "שזרעה", "וצמחה", "ואכלה", "חגב", "אבל", "זרעה", "ולא", "צמחה", "מצי", "אמר", "ליה", "בעל", "הקרקע", "כל", "ימי", "זרע", "זרעא", "לה", "ואזיל", "ועד", "אימת", "אמר", "רב", "פפא", "עד", "דאתו", "אריסי", "מדברא", "וקיימא", "כימה", "ארישייהו"]

def words : List String := paragraph3 ++ paragraph4
abbrev mustSowAgain (sprouted inSeason : Bool) := !sprouted && inSeason

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 2 = ["כרבי", "דאמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 15).take 2 = ["ריש", "לקיש"]) else
  if p = «rav-pappa» then decide ((words.drop 42).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (rabbi other : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 1).take 6 = ["כרבי", "דאמר", "בתרי", "זימני", "הוי", "חזקה"] ∧
     (words.drop 9).take 5 = ["דאמר", "בתלת", "זימני", "הוי", "חזקה"]) ∧
    (rabbi = 2 → other = 3 → other - rabbi = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 24).take 9 = ["אבל", "זרעה", "ולא", "צמחה", "מצי", "אמר", "ליה", "בעל", "הקרקע"]) ∧
    (mustSowAgain false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoOrThreeFailedSowings
