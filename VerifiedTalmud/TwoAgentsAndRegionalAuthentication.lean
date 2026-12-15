import VerifiedTalmud.Catalog
/-! 2b:1–4. Compare the initial explanations alone. Two agents can authenticate but their number does not change local expertise. With one agent compare travel between domestic regions with travel within one overseas region. Assume witnesses available locally. -/
namespace Talmud.TwoAgentsAndRegionalAuthentication
open Catalog

def paragraph1 : List String := ["לפי", "שאין", "בקיאין", "לשמה"]
def paragraph2 : List String := ["רבא", "אמר", "לפי", "שאין", "עדים", "מצויין", "לקיימו"]
def paragraph3 : List String := ["מאי", "בינייהו", "איכא", "בינייהו", "דאתיוהו", "בי", "תרי", "אי", "נמי", "ממדינה", "למדינה", "בארץ", "ישראל"]
def paragraph4 : List String := ["אי", "נמי", "באותה", "מדינה", "במדינת", "הים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev concern (rava overseas distant two : Bool) := if rava then distant && !two else overseas

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["לפי", "שאין", "בקיאין", "לשמה"] ∧
     (words.drop 4).take 7 = ["רבא", "אמר", "לפי", "שאין", "עדים", "מצויין", "לקיימו"] ∧
     (words.drop 13).take 5 = ["איכא", "בינייהו", "דאתיוהו", "בי", "תרי"]) ∧
    (concern false true true true = true ∧ concern true true true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 6 = ["אי", "נמי", "ממדינה", "למדינה", "בארץ", "ישראל"] ∧
     (words.drop 24).take 6 = ["אי", "נמי", "באותה", "מדינה", "במדינת", "הים"]) ∧
    (concern r false true false ≠ concern r true false false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoAgentsAndRegionalAuthentication
