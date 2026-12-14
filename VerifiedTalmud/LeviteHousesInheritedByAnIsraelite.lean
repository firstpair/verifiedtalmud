import VerifiedTalmud.Catalog
/-! 33b:4–6. The first flag selects Rabbi’s view, the second says the owner is a Levite, the third that the house is in a Levite city. Rabbi requires both; the Sages require only the city. In Rabbi’s view he does not, whatever the city, because he is not a Levite. -/
namespace Talmud.LeviteHousesInheritedByAnIsraelite
open Catalog

def paragraph4 : List String := ["מתני׳", "ישראל", "שירש", "אבי", "אמו", "לוי", "אינו", "גואל", "כסדר", "הזה", "וכן", "לוי", "שירש", "את", "אבי", "אמו", "ישראל", "אינו", "גואל", "כסדר", "הזה"]
def paragraph5 : List String := ["שנאמר", "(ויקרא", "כה,", "לג)", "כי", "בתי", "ערי", "הלוים", "היא", "אחוזתם", "עד", "שיהא", "לוי", "וערי", "הלוים", "דברי", "רבי", "וחכמים", "אומרים", "אין", "דברים", "הללו", "אמורים", "אלא", "בערי", "הלוים:"]
def paragraph6 : List String := ["גמ׳", "ואלא", "כמאן", "כבן", "לוי", "והדר", "תני", "עד", "שיהא", "לוי", "וערי", "הלוים"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev appliesTo (rabbiView leviteOwner leviteCity : Bool) := if rabbiView then leviteOwner && leviteCity else leviteCity

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 36).take 3 = ["דברי", "רבי", "וחכמים"]) else
  false

theorem textualCase (o c : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 31).take 5 = ["עד", "שיהא", "לוי", "וערי", "הלוים"]) ∧
    (appliesTo true o c = true ↔ o = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 9 = ["ישראל", "שירש", "אבי", "אמו", "לוי", "אינו", "גואל", "כסדר", "הזה"]) ∧
    (appliesTo true false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LeviteHousesInheritedByAnIsraelite
