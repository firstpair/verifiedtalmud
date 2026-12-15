import VerifiedTalmud.Catalog
/-! 41b:2–3. Rabba asked Rav Huna this very question and he could not resolve it. The first flag is that Rav Huna had heard the tradition; the second that he was asked before hearing it. Rabba asked before Rav Huna heard the ruling; Mar Zutra taught it after he heard it. -/
namespace Talmud.BeforeAndAfterRavHunaHeard
open Catalog

def paragraph2 : List String := ["ולטעמיך", "הא", "דדרש", "מר", "זוטרא", "משמיה", "דרב", "הונא", "הלכה", "מתענה", "ומשלים", "הא", "בעא", "מיניה", "רבה", "מרב", "הונא", "ולא", "פשט", "ליה"]
def paragraph3 : List String := ["אלא", "הא", "מקמי", "דשמעה", "והא", "לבתר", "דשמעה", "הכא", "נמי", "הא", "מקמי", "דשמעה", "הא", "לבתר", "דשמעה"]

def words : List String := paragraph2 ++ paragraph3
abbrev couldAnswer (heardTradition askedEarlier : Bool) := heardTradition && !askedEarlier

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 3).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-huna» then decide ((words.drop 6).take 2 = ["דרב", "הונא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 14).take 1 = ["רבה"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 11).take 9 = ["הא", "בעא", "מיניה", "רבה", "מרב", "הונא", "ולא", "פשט", "ליה"]) ∧
    (couldAnswer h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 20).take 7 = ["אלא", "הא", "מקמי", "דשמעה", "והא", "לבתר", "דשמעה"]) ∧
    (couldAnswer true false = true ∧ couldAnswer false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.BeforeAndAfterRavHunaHeard
