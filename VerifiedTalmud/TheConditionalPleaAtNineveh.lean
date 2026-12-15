import VerifiedTalmud.Catalog
/-! 16a:11–12. Jonah is cited as the book. The conditional is the reported plea of the people, with divine mercy first and their own mercy second. The described separation accompanies the appeal. The one-way condition alone permits either response when mercy is shown. -/
namespace Talmud.TheConditionalPleaAtNineveh
open Catalog

def paragraph11 : List String := ["(יונה", "ג,", "ח)", "ויתכסו", "שקים", "האדם", "והבהמה", "מאי", "הוו", "עבדי", "אסרא", "הבהמות", "לחוד", "ואת", "הוולדות", "לחוד", "אמרו", "לפניו", "רבונו", "של", "עולם", "אם", "אין", "אתה", "מרחם", "עלינו", "אין", "אנו", "מרחמים", "על", "אלו"]
def paragraph12 : List String := ["(יונה", "ג,", "ח)", "ויקראו", "אל", "אלהים", "בחזקה", "מאי", "אמור", "אמרו", "לפניו", "רבונו", "של", "עולם", "עלוב", "ושאינו", "עלוב", "צדיק", "ורשע", "מי", "נדחה", "מפני", "מי"]

def words : List String := paragraph11 ++ paragraph12
abbrev plea67 (shown extended : Bool) := shown = false → extended = false

def inPassage (p : Person) : Bool :=
  if p = «jonah» then decide ((words.drop 0).take 1 = ["(יונה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «jonah» = true ∧
     (words.drop 21).take 10 = ["אם", "אין", "אתה", "מרחם", "עלינו", "אין", "אנו", "מרחמים", "על", "אלו"]) ∧
    (plea67 s true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «jonah» = true ∧
     (words.drop 10).take 6 = ["אסרא", "הבהמות", "לחוד", "ואת", "הוולדות", "לחוד"] ∧
     (words.drop 34).take 4 = ["ויקראו", "אל", "אלהים", "בחזקה"]) ∧
    (plea67 true false ∧ plea67 true true ∧ ¬ plea67 false true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheConditionalPleaAtNineveh
