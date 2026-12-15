import VerifiedTalmud.Catalog
/-! 104b:12. The first flag marks that the husband heeded the ruling, the second that a ruling was given. He did not heed the ruling to pay the marriage contract, so the judge, Rabba bar Sheila (named in the English, not in this paragraph’s Hebrew), wrote her an authorization to seize his property. The first flag marks that the judgment was correct, the second that the losing party appealed. The husband came before Rava, who said: he has judged you well, so the ruling stands despite the appeal. -/
namespace Talmud.RavaUpholdsRabbaBarSheila
open Catalog

def words : List String := ["לא", "אשגח", "כתב", "לה", "אדרכתא", "אניכסיה", "אתא", "לקמיה", "דרבא", "א\"ל", "חזי", "מר", "היכי", "דנן", "א\"ל", "שפיר", "דנך"]

abbrev seizureWritten (heeded ruled : Bool) : Bool := ruled && !heeded
abbrev standsAfterAppeal (judgedWell appealed : Bool) : Bool := judgedWell || !appealed

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["דרבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["לא", "אשגח", "כתב", "לה", "אדרכתא", "אניכסיה"]) ∧
    (seizureWritten h true = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 3 = ["אתא", "לקמיה", "דרבא"] ∧
     (words.drop 15).take 2 = ["שפיר", "דנך"]) ∧
    (standsAfterAppeal true a = true ∧ standsAfterAppeal false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RavaUpholdsRabbaBarSheila
