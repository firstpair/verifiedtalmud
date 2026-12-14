import VerifiedTalmud.Catalog
/-! 27b:3–4. The flags mark the paramour and the wife; the doubled “and it shall come” extends the test to him. The flags mark the husband and the paramour; the doubled “defiled” forbids her to both. -/
namespace Talmud.WaterTestsHimAsItTestsHer
open Catalog

def paragraph3 : List String := ["מתני׳", "כשם", "שהמים", "בודקין", "אותה", "כך", "המים", "בודקין", "אותו", "שנאמר", "(במדבר", "ה,", "כב)", "ובאו", "ובאו"]
def paragraph4 : List String := ["כשם", "שאסורה", "לבעל", "כך", "אסורה", "לבועל", "שנאמר", "(במדבר", "ה,", "יג)", "נטמאה", "ונטמאה", "דברי", "ר'", "עקיבא"]

def words : List String := paragraph3 ++ paragraph4
abbrev tested (isParamour isWife : Bool) := isParamour || isWife
abbrev forbiddenTo (husband paramour : Bool) := husband || paramour

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 27).take 3 = ["דברי", "ר'", "עקיבא"]) else
  false

theorem textualCase (w p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 1).take 8 = ["כשם", "שהמים", "בודקין", "אותה", "כך", "המים", "בודקין", "אותו"]) ∧
    (tested true w = true ∧ tested p true = true ∧ tested false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

theorem consequence (p h : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 15).take 6 = ["כשם", "שאסורה", "לבעל", "כך", "אסורה", "לבועל"]) ∧
    (forbiddenTo true p = true ∧ forbiddenTo h true = true ∧ forbiddenTo false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

end Talmud.WaterTestsHimAsItTestsHer
