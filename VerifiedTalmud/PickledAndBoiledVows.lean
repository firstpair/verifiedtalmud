import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 51b:1–2. The first flag marks the wording with the definite article; the second marks pickled vegetables. Count the four forms he asks about; the question is left open. -/
namespace Talmud.PickledAndBoiledVows
open Catalog

def paragraph1 : List String := ["מתני׳", "מן", "הכבוש", "אין", "אסור", "אלא", "מן", "הכבוש", "של", "ירק", "כבוש", "שאני", "טועם", "אסור", "בכל", "הכבושים", "מן", "השלוק", "אינו", "אסור", "אלא", "מן", "השלוק", "של", "בשר", "שלוק", "שאני", "טועם", "אסור", "בכל", "השלוקים:"]
def paragraph2 : List String := ["גמ׳", "א\"ל", "רב", "אחא", "בריה", "דרב", "אויא", "לרב", "אשי", "אמר", "דכביש", "מאי", "דשליק", "מאי", "דצלי", "מאי", "דמליח", "מאי", "היכין", "משמע", "תיבעי:"]

def words : List String := paragraph1 ++ paragraph2
abbrev forbidden (definite vegetable : Bool) := !definite || vegetable

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-avya» then decide ((words.drop 34).take 4 = ["אחא", "בריה", "דרב", "אויא"]) else
  if p = «rav-ashi» then decide ((words.drop 39).take 1 = ["אשי"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 1).take 9 = ["מן", "הכבוש", "אין", "אסור", "אלא", "מן", "הכבוש", "של", "ירק"]) ∧
    (forbidden true v = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (a b c d : Nat) :
    (inPassage «rav-aha-b-rav-avya» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 41).take 8 = ["דכביש", "מאי", "דשליק", "מאי", "דצלי", "מאי", "דמליח", "מאי"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PickledAndBoiledVows
