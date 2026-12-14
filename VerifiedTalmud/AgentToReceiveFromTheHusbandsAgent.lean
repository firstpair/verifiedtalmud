import VerifiedTalmud.Catalog
/-! 63b:8–11. The first flag marks receipt from the husband’s agent and the second the ruling of Rav. Rav forbids it and Rabbi Ḥanina permits it. One reason given is the husband’s dignity, another the woman’s courtyard; both reasons yield Rav’s ruling, while on Rabbi Ḥanina’s view the agent is valid. -/
namespace Talmud.AgentToReceiveFromTheHusbandsAgent
open Catalog

def paragraph8 : List String := ["אמר", "רב", "אין", "האשה", "עושה", "שליח", "לקבל", "לה", "גיטה", "מיד", "שליח", "בעלה", "ור'", "חנינא", "אמר", "אשה", "עושה", "שליח", "לקבל", "לה", "גיטה", "מיד", "שליח", "בעלה"]
def paragraph9 : List String := ["מ\"ט", "דרב", "איבעית", "אימא", "משום", "בזיון", "דבעל"]
def paragraph10 : List String := ["אב\"א", "משום", "חצרה", "הבא", "לאחר", "מיכן"]
def paragraph11 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דקדמה", "איהי", "ושויה", "שליח", "מעיקרא"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev validAgent (fromHusbandsAgent ravView : Bool) := !fromHusbandsAgent || !ravView

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 13).take 2 = ["חנינא", "אמר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 2).take 10 = ["אין", "האשה", "עושה", "שליח", "לקבל", "לה", "גיטה", "מיד", "שליח", "בעלה"]) ∧
    (validAgent true r = !r ∧ validAgent false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 26).take 5 = ["איבעית", "אימא", "משום", "בזיון", "דבעל"]) ∧
    (validAgent true true = false ∧ validAgent f false = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.AgentToReceiveFromTheHusbandsAgent
