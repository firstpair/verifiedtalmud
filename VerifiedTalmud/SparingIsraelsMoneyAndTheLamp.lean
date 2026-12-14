import VerifiedTalmud.Catalog
/-! 86b:4–6. The Torah spared Israel’s money. God needs neither food nor light; the first flag marks a need for light. Rabbi Shmuel bar Naḥmani reads “for you, not for Me” the same way. -/
namespace Talmud.SparingIsraelsMoneyAndTheLamp
open Catalog

def paragraph4 : List String := ["מאי", "חיסכון", "אמר", "רבי", "אלעזר", "התורה", "חסה", "על", "ממונן", "של", "ישראל"]
def paragraph5 : List String := ["(ויקרא", "כד,", "ב)", "צו", "את", "בני", "ישראל", "ויקחו", "אליך", "שמן", "זית", "זך", "אמר", "רבי", "שמואל", "בר", "נחמני", "אליך", "ולא", "לי", "לא", "לאורה", "אני", "צריך:"]
def paragraph6 : List String := ["שלחן", "בצפון", "ומנורה", "בדרום", "אמר", "ר'", "זריקא", "אמר", "ר'", "אלעזר", "לא", "לאכילה", "אני", "צריך", "ולא", "לאורה", "אני", "צריך"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev forLight (godNeedsLight testimony : Bool) := godNeedsLight && !testimony

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 4 = ["אמר", "רבי", "אלעזר", "התורה"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 25).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-zerika» then decide ((words.drop 41).take 2 = ["זריקא", "אמר"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-zerika» = true ∧
     (words.drop 5).take 6 = ["התורה", "חסה", "על", "ממונן", "של", "ישראל"]) ∧
    (forLight false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-zerika» = true ∧
     (words.drop 45).take 8 = ["לא", "לאכילה", "אני", "צריך", "ולא", "לאורה", "אני", "צריך"]) ∧
    (forLight false t = false ∧ forLight true true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SparingIsraelsMoneyAndTheLamp
