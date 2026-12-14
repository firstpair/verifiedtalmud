import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 35a:6–8. The first flag takes Rabbi Meir’s view against the Rabbis, who see no misuse in konamot. The second says the loaf itself was declared like consecrated property, not only forbidden to the speaker. The loaf is forbidden to the recipient. Like one who spends consecrated money thinking it ordinary, he commits misuse once he spends it. -/
namespace Talmud.KonamLoafAndMisuse
open Catalog

def paragraph6 : List String := ["כתנאי", "קונם", "ככר", "זו", "הקדש", "ואכלה", "בין", "הוא", "ובין", "חבירו", "מעל", "לפיכך", "יש", "לה", "פדיון", "ככר", "זו", "עלי", "להקדש", "ואכלה", "הוא", "מעל", "חבירו", "לא", "מעל", "לפיכך", "אין", "לה", "פדיון", "דברי", "רבי", "מאיר"]
def paragraph7 : List String := ["וחכמים", "אומרים", "בין", "כך", "ובין", "כך", "לא", "מעל", "לפי", "שאין", "מעילה", "בקונמות"]
def paragraph8 : List String := ["אמר", "ליה", "רב", "אחא", "בריה", "דרב", "אוויא", "לרב", "אשי", "ככרי", "עליך", "ונתנה", "לו", "במתנה", "מי", "מעל", "למעול", "נותן", "הא", "לא", "אסירא", "עליה", "למעול", "מקבל", "יכול", "דאמר", "היתירא", "בעיתי", "איסורא", "לא", "בעיתי", "אמר", "ליה", "מקבל", "מעל", "לכשיוציא", "שכל", "המוציא", "מעות", "הקדש", "לחולין", "כסבור", "של", "חולין", "הוא", "מועל", "אף", "זה", "מועל"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev otherMisuses (meirView loafConsecrated : Bool) := meirView && loafConsecrated
abbrev recipientMisuses (spent forbiddenToHim : Bool) := spent && forbiddenToHim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 29).take 3 = ["דברי", "רבי", "מאיר"]) else
  if p = «rav-aha-b-rav-avya» then decide ((words.drop 46).take 5 = ["רב", "אחא", "בריה", "דרב", "אוויא"]) else
  if p = «rav-ashi» then decide ((words.drop 51).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 1).take 10 = ["קונם", "ככר", "זו", "הקדש", "ואכלה", "בין", "הוא", "ובין", "חבירו", "מעל"]) ∧
    (otherMisuses true c = c ∧ otherMisuses false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 77).take 3 = ["מקבל", "מעל", "לכשיוציא"]) ∧
    (recipientMisuses s true = s ∧ recipientMisuses false f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.KonamLoafAndMisuse
