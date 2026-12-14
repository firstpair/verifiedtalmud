import VerifiedTalmud.Catalog
/-! 8a:16–17. The flag marks the words “from the impurities of the holy” in the verse itself. Rabbi Shimon learns from them in their own place; Rabbi Yehuda needs them for another lesson. The first flag marks the verse that the same rite is done in the Sanctuary, the second Rabbi Yehuda’s other reading of “and so shall he do”. Without the verse one might bring another bull and goat. -/
namespace Talmud.GoatAtonementFromItsOwnPlace
open Catalog

def paragraph16 : List String := ["אמר", "מר", "ר'", "שמעון", "אומר", "ממקומו", "הוא", "מוכרע", "הרי", "הוא", "אומר", "(ויקרא", "טז,", "טז)", "וכפר", "על", "הקדש", "מטומאות", "מטומאתו", "של", "קודש", "כו'", "שפיר", "קאמר", "רבי", "שמעון", "ורבי", "יהודה", "אמר", "לך", "ההוא", "מיבעי", "ליה", "כי", "היכי", "דעביד", "לפני", "ולפנים", "הכי", "נעביד", "בהיכל"]
def paragraph17 : List String := ["ורבי", "שמעון", "ההוא", "(ויקרא", "טז,", "טז)", "מוכן", "יעשה", "נפקא", "ורבי", "יהודה", "אי", "מההיא", "הוה", "אמינא", "ניתי", "פר", "ושעיר", "אחריני", "ונעביד", "קמ\"ל", "ור'", "שמעון", "וכן", "יעשה", "לאהל", "מועד", "מיניה", "משמע"]

def words : List String := paragraph16 ++ paragraph17
abbrev ownPlace (p : Person) (versePresent : Bool) : Bool := if p = «shimon-bar-yochai» then versePresent else false
abbrev extraAnimals (sameRiteVerse yehudaReading : Bool) := !sameRiteVerse && yehudaReading

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 4 = ["ר'", "שמעון", "אומר", "ממקומו"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 26).take 4 = ["ורבי", "יהודה", "אמר", "לך"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 3 = ["ממקומו", "הוא", "מוכרע"]) ∧
    (ownPlace «shimon-bar-yochai» v = v ∧ ownPlace «rabbi-yehudah-b-ilai» v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (y : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 54).take 7 = ["הוה", "אמינא", "ניתי", "פר", "ושעיר", "אחריני", "ונעביד"]) ∧
    (extraAnimals true y = false ∧ extraAnimals false true = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.GoatAtonementFromItsOwnPlace
