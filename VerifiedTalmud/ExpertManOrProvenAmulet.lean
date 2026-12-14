import VerifiedTalmud.Catalog
/-! 61a:14–16. The first flag selects Rav Pappa’s reading, the second says the writer is an expert, the third that this amulet has been proven. On his reading the expert writer suffices. The number is how many times it has healed. It must have healed three times. -/
namespace Talmud.ExpertManOrProvenAmulet
open Catalog

def paragraph14 : List String := ["ולא", "בקמיע", "בזמן", "שאינו", "מן", "המומחה:", "אמר", "רב", "פפא", "לא", "תימא", "עד", "דמומחה", "גברא", "ומומחה", "קמיע", "אלא", "כיון", "דמומחה", "גברא", "אף", "על", "גב", "דלא", "מומחה", "קמיע"]
def paragraph15 : List String := ["דיקא", "נמי", "דקתני", "ולא", "בקמיע", "בזמן", "שאינו", "מן", "המומחה", "ולא", "קתני", "בזמן", "שאינו", "מומחה", "ש\"מ:"]
def paragraph16 : List String := ["ת\"ר", "איזהו", "קמיע", "מומחה", "כל", "שריפא", "ושנה", "ושלש", "אחד", "קמיע", "של", "כתב", "ואחד", "קמיע", "של", "עיקרין", "אחד", "חולה", "שיש", "בו", "סכנה", "ואחד", "חולה", "שאין", "בו", "סכנה"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev mayGoOut (papaView expertMan provenAmulet : Bool) := if papaView then expertMan else expertMan && provenAmulet
abbrev proven (cures : Nat) : Prop := 3 ≤ cures

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 6).take 5 = ["אמר", "רב", "פפא", "לא", "תימא"]) else
  false

theorem textualCase (e a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 17).take 9 = ["כיון", "דמומחה", "גברא", "אף", "על", "גב", "דלא", "מומחה", "קמיע"]) ∧
    (mayGoOut true e a = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem consequence (c : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 45).take 4 = ["כל", "שריפא", "ושנה", "ושלש"]) ∧
    ((c = 3 → proven c) ∧ (c = 2 → ¬ proven c)) := by
  refine ⟨by decide, ?_⟩
  unfold proven
  omega

end Talmud.ExpertManOrProvenAmulet
