import VerifiedTalmud.Catalog
/-! 23a:10–11. Rabbi Meir: a slave goes free with money given by others and with a bill by himself. Rava: with money the master’s receipt effects it, with a bill the receipt by others. The first flag marks money, the second that it goes through others. The Rabbis: with money by himself and with a bill through others, the reverse of Rabbi Meir. The flag marks that it goes through others. -/
namespace Talmud.MasterReceivesTheMoney
open Catalog

def paragraph10 : List String := ["רבא", "אמר", "כסף", "קבלת", "רבו", "גרמה", "לו", "שטר", "קבלת", "אחרים", "גרמה", "לו:"]
def paragraph11 : List String := ["וחכמים", "אומרים", "בכסף", "ע\"י", "עצמו:", "בכסף", "ע\"י", "עצמו", "אין", "ע\"י", "אחרים", "לא", "אמאי", "נהי", "נמי", "דשלא", "מדעתו", "מכדי", "שמענא", "להו", "לרבנן", "דאמרי", "זכות", "הוא", "שיצא", "מתחת", "יד", "רבו", "לחירות", "ותנינא", "זכין", "לאדם", "שלא", "בפניו", "ואין", "חבין", "לו", "אלא", "בפניו"]

def words : List String := paragraph10 ++ paragraph11
abbrev meirValid (money viaOthers : Bool) : Bool := if money then viaOthers else !viaOthers
abbrev sagesValid (money viaOthers : Bool) : Bool := if money then !viaOthers else viaOthers

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 1 = ["רבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["כסף", "קבלת", "רבו", "גרמה", "לו"]) ∧
    (meirValid true true = true ∧ meirValid false o = !o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 12).take 5 = ["וחכמים", "אומרים", "בכסף", "ע\"י", "עצמו:"]) ∧
    (sagesValid true false = true ∧ sagesValid false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.MasterReceivesTheMoney
