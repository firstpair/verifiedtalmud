import VerifiedTalmud.Catalog
/-! 10b:14–17. In the reply for Rabbi Yehuda record consecration and substitution separately. A vital limb supplies the special case. Treat consecrating as conferring a new status. This isolates the objection without deciding the subsequent reply. -/
namespace Talmud.YehudaOnLimbsAndExistingSanctity
open Catalog

def paragraph14 : List String := ["הא", "מני", "רבי", "יהודה", "היא", "דאמר", "הולד", "עושה", "תמורה"]
def paragraph15 : List String := ["אי", "ר'", "יהודה", "תמורה", "הוא", "דלא", "עבדי", "הא", "מקדש", "קדשי", "הא\"ר", "יהודה", "אברין", "לא", "קדשי", "(אמר)", "הכא", "במאי", "עסקינן", "באבר", "שהנשמה", "תלויה", "בו"]
def paragraph16 : List String := ["איתיביה", "מקדישין", "אברין", "ועוברין", "אבל", "לא", "ממירין", "הכא", "נמי", "בולדי", "קדשים"]
def paragraph17 : List String := ["אי", "בולדי", "קדשים", "מאי", "מקדישין", "הא", "קדישי", "וקיימי"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev newStatus (already effective : Bool) := !already && effective
abbrev limb (vital : Bool) := (vital,false)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 21).take 3 = ["אברין", "לא", "קדשי"] ∧
     (words.drop 25).take 7 = ["הכא", "במאי", "עסקינן", "באבר", "שהנשמה", "תלויה", "בו"]) ∧
    (limb v = (true,false) ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 4 = ["הכא", "נמי", "בולדי", "קדשים"] ∧
     (words.drop 46).take 5 = ["מאי", "מקדישין", "הא", "קדישי", "וקיימי"]) ∧
    (newStatus true e = false ∧ newStatus false e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.YehudaOnLimbsAndExistingSanctity
