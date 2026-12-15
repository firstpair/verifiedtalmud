import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 86b:23–25. The flags mark that the halakha follows Rabbi Elazar in bills of divorce, as Reish Lakish rules (Rabbi Yosei bar Ḥanina reporting), and that the bill was delivered before witnesses, which is Rabbi Elazar’s condition (assumed from the mishna’s context). Rabbi Yoḥanan holds that for the Rabbis it has not even the trace of a bill. Rabbi Elazar here is the Tanna; he is left unnamed because the catalog cannot settle which Elazar. Rabbi Abba bar Zavda sends to Marei bar Mar, who is to ask Rav Huna: three people stand in the chain, so the question passes through two links. -/
namespace Talmud.MareiBarMarAsksRavHuna
open Catalog

def paragraph23 : List String := ["וכן", "אמר", "ר'", "יוסי", "בר'", "חנינא", "אמר", "ריש", "לקיש", "הלכה", "כרבי", "אלעזר", "בגיטין", "ור'", "יוחנן", "אמר", "אפילו", "ריח", "הגט", "אין", "בו"]
def paragraph24 : List String := ["לימא", "ר'", "יוחנן", "לית", "ליה", "דר'", "אלעזר", "הכי", "קאמר", "לרבנן", "אפילו", "ריח", "הגט", "אין", "בו"]
def paragraph25 : List String := ["שלח", "ליה", "ר'", "אבא", "בר", "זבדא", "למרי", "בר", "מר", "בעי", "מיניה", "מרב", "הונא", "הלכה", "כר'", "אלעזר", "בגיטין", "או", "אין", "הלכה"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev validByElazar (followsElazar deliveredBeforeWitnesses : Bool) : Bool := followsElazar && deliveredBeforeWitnesses
abbrev relayLinks (people : Nat) : Nat := people - 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 5).take 1 = ["חנינא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 1 = ["לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 39).take 3 = ["אבא", "בר", "זבדא"]) else
  if p = «marei-b-mar» then decide ((words.drop 42).take 3 = ["למרי", "בר", "מר"]) else
  if p = «rav-huna» then decide ((words.drop 48).take 1 = ["הונא"]) else
  false

theorem textualCase (f d : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «marei-b-mar» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 9).take 4 = ["הלכה", "כרבי", "אלעזר", "בגיטין"]) ∧
    (validByElazar f d = true ↔ f = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

theorem consequence (p : Nat) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «marei-b-mar» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 45).take 4 = ["בעי", "מיניה", "מרב", "הונא"]) ∧
    (p = 3 → relayLinks p = 2) := by
  refine ⟨by decide, ?_⟩
  unfold relayLinks
  omega

end Talmud.MareiBarMarAsksRavHuna
