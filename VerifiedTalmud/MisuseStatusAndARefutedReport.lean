import VerifiedTalmud.Catalog
/-! 47b:11–13. Start the lesser offering’s portions outside misuse liability and the most sacred meat inside. Compute the reported outcome before the objection. Take the cited refutation as defeating arguments dependent on this report alone. No alternative ruling is inferred. -/
namespace Talmud.MisuseStatusAndARefutedReport
open Catalog

def paragraph11 : List String := ["אינה", "מביאה", "לידי", "מעילה", "באימורי", "קדשים", "קלים"]
def paragraph12 : List String := ["ואינה", "מוציאה", "מידי", "מעילה", "בבשר", "קדשי", "קדשים"]
def paragraph13 : List String := ["לאו", "איתותב", "דרב", "גידל", "אמר", "רב"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev afterReportedRite (alreadySubject : Bool) := alreadySubject
abbrev usableObjection (reportStands reliesOnlyOnReport : Bool) := reportStands || !reliesOnlyOnReport

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 16).take 2 = ["דרב", "גידל"]) else
  if p = «rav» then decide ((words.drop 19).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 7 = ["אינה", "מביאה", "לידי", "מעילה", "באימורי", "קדשים", "קלים"] ∧
     (words.drop 7).take 7 = ["ואינה", "מוציאה", "מידי", "מעילה", "בבשר", "קדשי", "קדשים"]) ∧
    (afterReportedRite false = false ∧ afterReportedRite true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-giddel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 14).take 6 = ["לאו", "איתותב", "דרב", "גידל", "אמר", "רב"]) ∧
    (usableObjection false r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MisuseStatusAndARefutedReport
