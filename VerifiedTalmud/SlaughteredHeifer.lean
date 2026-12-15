import VerifiedTalmud.Catalog
/-! 25a:3–5. The first flag marks a slaughter that renders the animal fit to eat, the second Rabbi Shimon’s view; for him an unfit slaughter is not slaughter, while for the Rabbis it is. ר"ש in this tannaitic dispute is Rabbi Shimon bar Yoḥai; the speaker, Rav Hamnuna in the English, is not named in the Hebrew. The first flag marks the red heifer, the second slaughter; the red heifer is fit with slaughter and unfit with neck-breaking, and the other heifer the reverse. -/
namespace Talmud.SlaughteredHeifer
open Catalog

def paragraph3 : List String := ["בשלמא", "לדידי", "דאמינא", "מחיים", "בהא", "פליגי", "ר\"ש", "ורבנן", "דר\"ש", "סבר", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"]
def paragraph4 : List String := ["ורבנן", "אמרי", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה", "אלא", "אי", "אמרת", "לאחר", "עריפה", "אמאי", "פטר", "ר\"ש", "שחיטה", "ראויה", "היא"]
def paragraph5 : List String := ["וכי", "תימא", "סבר", "ר\"ש", "עגלה", "בשחיטה", "כשרה", "והתנן", "כשר", "בפרה", "פסול", "בעגלה", "ערופה", "פסול", "בפרה", "כשר", "בעגלה", "ערופה", "פרה", "בשחיטה", "כשרה", "בעריפה", "פסולה", "עגלה", "בעריפה", "כשרה", "בשחיטה", "פסולה"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev isSlaughter (rendersFit followsShimon : Bool) := rendersFit || !followsShimon
abbrev fitRite (isRedCow bySlaughter : Bool) := isRedCow == bySlaughter

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 6).take 2 = ["ר\"ש", "ורבנן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 10).take 6 = ["שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה"]) ∧
    (isSlaughter false s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (c : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 52).take 5 = ["פרה", "בשחיטה", "כשרה", "בעריפה", "פסולה"]) ∧
    (fitRite c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SlaughteredHeifer
