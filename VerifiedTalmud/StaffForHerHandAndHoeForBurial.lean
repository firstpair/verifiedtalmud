import VerifiedTalmud.Catalog
/-! 65b:15–16. The first flag marks a woman who seeks a child to support her in old age, the second a commandment to be fruitful. Though not commanded, her claim of support led Rabbi Ami to compel the divorce. She needs a staff for her hand and a hoe for her burial; with that claim Rav Naḥman too compels him. -/
namespace Talmud.StaffForHerHandAndHoeForBurial
open Catalog

def paragraph15 : List String := ["כי", "ההיא", "דאתאי", "לקמיה", "דר'", "אמי", "אמרה", "ליה", "הב", "לי", "כתובה", "אמר", "לה", "זיל", "לא", "מיפקדת", "אמרה", "ליה", "מסיבו", "דילה", "מאי", "תיהוי", "עלה", "דהך", "אתתא", "אמר", "כי", "הא", "ודאי", "כפינן"]
def paragraph16 : List String := ["ההיא", "דאתאי", "לקמיה", "דרב", "נחמן", "אמר", "לה", "לא", "מיפקדת", "אמרה", "ליה", "לא", "בעיא", "הך", "אתתא", "חוטרא", "לידה", "ומרה", "לקבורה", "אמר", "כי", "הא", "ודאי", "כפינן"]

def words : List String := paragraph15 ++ paragraph16
abbrev compelled (wantsSupport commanded : Bool) : Bool := wantsSupport || commanded

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 5).take 1 = ["אמי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 34).take 1 = ["נחמן"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 18).take 7 = ["מסיבו", "דילה", "מאי", "תיהוי", "עלה", "דהך", "אתתא"]) ∧
    (compelled true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 41).take 8 = ["לא", "בעיא", "הך", "אתתא", "חוטרא", "לידה", "ומרה", "לקבורה"]) ∧
    (compelled true false = true ∧ compelled false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.StaffForHerHandAndHoeForBurial
