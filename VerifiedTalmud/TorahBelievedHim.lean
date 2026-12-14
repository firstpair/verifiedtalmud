import VerifiedTalmud.Catalog
/-! 54b:10. The flags record applying the strict rule and the Torah’s grant of credence. Rabbi Asi cites Rabbi Yoḥanan in the name of Rabbi Yose. With the Torah’s credence the man is believed under either approach. -/
namespace Talmud.TorahBelievedHim
open Catalog

def words : List String := ["ההוא", "דאמר", "ליה", "לחבריה", "טהרות", "שעשיתי", "עמך", "ביום", "פלוני", "נטמאו", "אתא", "לקמיה", "דרבי", "אמי", "אמר", "ליה", "שורת", "הדין", "אינו", "נאמן", "אמר", "לפניו", "רבי", "אסי", "רבי", "אתה", "אומר", "כן", "הכי", "אמר", "ר'", "יוחנן", "משום", "רבי", "יוסי", "מה", "אעשה", "שהתורה", "האמינתו"]

abbrev believed (strictLaw torahTrust : Bool) := !strictLaw || torahTrust

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 13).take 1 = ["אמי"]) else
  if p = «rabbi-assi» then decide ((words.drop 23).take 1 = ["אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 32).take 3 = ["משום", "רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 16).take 4 = ["שורת", "הדין", "אינו", "נאמן"]) ∧
    (believed true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 35).take 4 = ["מה", "אעשה", "שהתורה", "האמינתו"]) ∧
    (believed s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TorahBelievedHim
