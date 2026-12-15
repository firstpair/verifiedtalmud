import VerifiedTalmud.Catalog
/-! 9a:5–6. The first flag marks silk garments, the second an item whose value is plain. Silk needs no appraisal; another item of unclear worth does. The halakha also follows Rava, as Rav Naḥman stated. The first flag marks that he wrote a betrothal formula such as “Your daughter is betrothed to me”, the second that the paper or sherd is worth a peruta. The formula betroths her whatever the material is worth. -/
namespace Talmud.SilkNeedsNoAppraisalAndTheBetrothalNote
open Catalog

def paragraph5 : List String := ["והלכתא", "שיראי", "לא", "צריכי", "שומא", "והלכתא", "כר\"א", "והלכתא", "כרבא", "אמר", "רב", "נחמן:"]
def paragraph6 : List String := ["ת\"ר", "בשטר", "כיצד", "כתב", "לו", "על", "הנייר", "או", "על", "החרס", "אע\"פ", "שאין", "בו", "שוה", "פרוטה", "בתך", "מקודשת", "לי", "בתך", "מאורסת", "לי", "בתך", "לי", "לאינתו", "הרי", "זו", "מקודשת"]

def words : List String := paragraph5 ++ paragraph6
abbrev needsAppraisal (silk obviousValue : Bool) : Bool := !silk && !obviousValue
abbrev betrothedByDocument (formula worthPeruta : Bool) : Bool := formula || (formula && worthPeruta)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 8).take 1 = ["כרבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 10).take 2 = ["רב", "נחמן:"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 0).take 5 = ["והלכתא", "שיראי", "לא", "צריכי", "שומא"]) ∧
    (needsAppraisal true v = false ∧ needsAppraisal false false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 27).take 3 = ["בתך", "מקודשת", "לי"]) ∧
    (betrothedByDocument f false = f ∧ betrothedByDocument f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.SilkNeedsNoAppraisalAndTheBetrothalNote
