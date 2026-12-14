import VerifiedTalmud.Catalog
/-! 81b:1–3. The flags record a slaughter fit for human eating, one fit for the altar, and whether the altar’s consumption counts as eating. On this view it does not. The verse speaks of two kinds of eating, by a person and by the altar. Rabbi Yaakov, who transmits it, is not named. -/
namespace Talmud.EatingByTheAltar
open Catalog

def paragraph1 : List String := ["אלא", "אפילו", "שחט", "עולה", "ואחר", "כך", "שחט", "חולין", "פטור", "שחיטה", "קמייתא", "לאו", "שחיטה", "בת", "אכילה", "היא"]
def paragraph2 : List String := ["ורבי", "יעקב", "אמר", "רבי", "יוחנן", "אכילת", "מזבח", "שמה", "אכילה", "מאי", "טעמא", "דאמר", "קרא", "(ויקרא", "ז,", "יח)", "ואם", "האכל", "יאכל", "מבשר", "זבח", "שלמיו"]
def paragraph3 : List String := ["בשתי", "אכילות", "הכתוב", "מדבר", "אחד", "אכילת", "אדם", "ואחד", "אכילת", "מזבח:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev countsAsEatable (forHuman forAltar altarCounts : Bool) := forHuman || (altarCounts && forAltar)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 4 = ["אמר", "רבי", "יוחנן", "אכילת"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 7 = ["שחיטה", "קמייתא", "לאו", "שחיטה", "בת", "אכילה", "היא"]) ∧
    (countsAsEatable false a false = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 42).take 5 = ["אחד", "אכילת", "אדם", "ואחד", "אכילת"]) ∧
    (countsAsEatable h true true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.EatingByTheAltar
