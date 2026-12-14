import VerifiedTalmud.Catalog
/-! 41a:3–4. The first flag marks Rabbi Shimon’s view (cited by Rabbi Shimon ben Yehuda), the second the fine. The mishna: shame and blemish on his own word, never the fine; Rabbi Shimon: not even shame and blemish, since he cannot blemish her by his word. Rabbi Shimon is shimon-bar-yochai. Rav Pappa asks Abaye about three parties: the girl, her father and the family; the answer is that all three cannot be satisfied. -/
namespace Talmud.AdmittingHeSeducedAnothersDaughter
open Catalog

def paragraph3 : List String := ["מתניתין", "דלא", "כי", "האי", "תנא", "דתניא", "רבי", "שמעון", "בן", "יהודה", "אומר", "משום", "ר'", "שמעון", "אף", "בושת", "ופגם", "אינו", "משלם", "ע\"פ", "עצמו", "לא", "כל", "הימנו", "שיפגום", "בתו", "של", "פלוני"]
def paragraph4 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "ניחא", "לה", "לדידה", "מאי", "דלמא", "לא", "ניחא", "ליה", "לאביה", "ניחא", "ליה", "לאביה", "מאי", "דלמא", "לא", "ניחא", "להו", "לבני", "משפחה", "ניחא", "להו", "לבני", "משפחה", "מאי", "אי", "אפשר", "דליכא", "חד", "במדינת", "הים", "דלא", "ניחא", "ליה:"]

def words : List String := paragraph3 ++ paragraph4
abbrev paysOnOwnWord (shimonView isFine : Bool) : Bool := !shimonView && !isFine
abbrev partiesToSatisfy : Nat := 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((words.drop 6).take 4 = ["רבי", "שמעון", "בן", "יהודה"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 3 = ["משום", "ר'", "שמעון"]) else
  if p = «rav-pappa» then decide ((words.drop 30).take 3 = ["רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 32).take 2 = ["לאביי", "ניחא"]) else
  false

theorem textualCase (s f : Bool) :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 7 = ["אף", "בושת", "ופגם", "אינו", "משלם", "ע\"פ", "עצמו"]) ∧
    (paysOnOwnWord s f = true ↔ (s = false ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-yehudah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 46).take 6 = ["דלמא", "לא", "ניחא", "להו", "לבני", "משפחה"]) ∧
    (partiesToSatisfy = 3 ∧ paysOnOwnWord false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdmittingHeSeducedAnothersDaughter
