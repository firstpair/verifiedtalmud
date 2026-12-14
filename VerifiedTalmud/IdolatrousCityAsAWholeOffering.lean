import VerifiedTalmud.Catalog
/-! 111b:11–12. “Its spoil” and not the spoil of Heaven: consecrated items are redeemed, teruma left to rot, second tithe and sacred writings hidden; the rest is burned. The flags mark executing judgment on the city and burning all its spoil. Rabbi Shimon (written ר"ש in the mishna, taken to be Rabbi Shimon bar Yoḥai): God counts it as a burnt offering offered entirely before Him. -/
namespace Talmud.IdolatrousCityAsAWholeOffering
open Catalog

def paragraph11 : List String := ["שנאמר", "(דברים", "יג,", "יז)", "ושרפת", "באש", "את", "העיר", "ואת", "כל", "שללה", "כליל", "לה'", "אלהיך", "שללה", "ולא", "שלל", "שמים", "מכאן", "אמרו", "ההקדשות", "שבה", "יפדו", "ותרומות", "ירקבו", "מעשר", "שני", "וכתבי", "הקדש", "יגנזו"]
def paragraph12 : List String := ["כליל", "לה'", "אלהיך", "אמר", "ר\"ש", "אמר", "הקב\"ה", "אם", "אתם", "עושין", "דין", "בעיר", "הנדחת", "מעלה", "אני", "עליכם", "כאילו", "אתם", "מעלים", "עולה", "כליל", "לפני"]

def words : List String := paragraph11 ++ paragraph12
abbrev fate (item : String) : String := if item = "consecrated" then "redeemed" else if item = "teruma" then "left to rot" else if item = "second tithe" then "hidden" else "burned"
abbrev asWholeOffering (executesJudgment burnsAllSpoil : Bool) := executesJudgment && burnsAllSpoil

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 33).take 3 = ["אמר", "ר\"ש", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 5 = ["ההקדשות", "שבה", "יפדו", "ותרומות", "ירקבו"]) ∧
    (fate "consecrated" = "redeemed" ∧ fate "teruma" = "left to rot" ∧ fate "second tithe" = "hidden") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 46).take 6 = ["כאילו", "אתם", "מעלים", "עולה", "כליל", "לפני"]) ∧
    (asWholeOffering true true = true ∧ asWholeOffering true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IdolatrousCityAsAWholeOffering
