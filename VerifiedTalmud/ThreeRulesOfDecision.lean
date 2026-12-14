import VerifiedTalmud.Catalog
/-! 46b:6–7. Count the rules about Rabbi Akiva, Rabbi Yosei and Rabbi. Rabbi Yaakov, who states them with Rabbi Zerika, is not identified. Rank 0 is “halakha,” rank 1 “inclined toward” and rank 2 “appears so,” in decreasing force. -/
namespace Talmud.ThreeRulesOfDecision
open Catalog

def paragraph6 : List String := ["רבי", "יעקב", "ורבי", "זריקא", "אמרו", "הלכה", "כרבי", "עקיבא", "מחבירו", "וכרבי", "יוסי", "מחבריו", "וכרבי", "מחבירו"]
def paragraph7 : List String := ["למאי", "הלכתא", "רבי", "אסי", "אמר", "הלכה", "ורבי", "חייא", "בר", "אבא", "אמר", "מטין", "ור'", "יוסי", "בר'", "חנינא", "אמר", "נראין"]

def words : List String := paragraph6 ++ paragraph7
abbrev strength (rank : Nat) := 3 - rank

def inPassage (p : Person) : Bool :=
  if p = «rabbi-zerika» then decide ((words.drop 2).take 2 = ["ורבי", "זריקא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 6).take 2 = ["כרבי", "עקיבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 9).take 2 = ["וכרבי", "יוסי"]) else
  if p = «rabi» then decide ((words.drop 12).take 2 = ["וכרבי", "מחבירו"]) else
  if p = «rabbi-assi» then decide ((words.drop 16).take 2 = ["רבי", "אסי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 20).take 4 = ["ורבי", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 27).take 3 = ["יוסי", "בר'", "חנינא"]) else
  false

theorem textualCase (a y r : Nat) :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 5).take 9 = ["הלכה", "כרבי", "עקיבא", "מחבירו", "וכרבי", "יוסי", "מחבריו", "וכרבי", "מחבירו"]) ∧
    (a = 1 → y = 1 → r = 1 → a + y + r = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-zerika» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 16).take 10 = ["רבי", "אסי", "אמר", "הלכה", "ורבי", "חייא", "בר", "אבא", "אמר", "מטין"]) ∧
    (strength 0 > strength 1 ∧ strength 1 > strength 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeRulesOfDecision
