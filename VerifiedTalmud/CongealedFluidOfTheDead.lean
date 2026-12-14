import VerifiedTalmud.Catalog
/-! 50a:4–6. The first flag marks that the fluid is known to be from the corpse, the second that it congealed. Netzel is flesh of a corpse that congealed or fluid that was boiled. The flags are as above. If it is known to be from the corpse it is impure regardless; Rabbi Yirmeya says the mishna speaks of an unspecified fluid: if it congealed it is fluid of the corpse, and if not it may be phlegm or spittle. -/
namespace Talmud.CongealedFluidOfTheDead
open Catalog

def paragraph4 : List String := ["על", "כזית", "מת", "ועל", "כזית", "נצל:", "ואיזהו", "נצל", "בשר", "המת", "שקרש", "ומוהל", "שהרתיח"]
def paragraph5 : List String := ["היכי", "דמי", "אילימא", "דלא", "ידעינן", "דדידיה", "הוא", "כי", "קרש", "מאי", "הוי", "אלא", "דידעינן", "דדידיה", "הוא", "אף", "על", "גב", "דלא", "קרש"]
def paragraph6 : List String := ["אמר", "ר'", "ירמיה", "בסתם", "אי", "קרש", "מוהל", "הוא", "לא", "קרש", "דלמא", "כיחו", "וניעו", "הוא"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6
abbrev netzel (fromCorpseKnown congealed : Bool) := fromCorpseKnown || congealed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 35).take 2 = ["ירמיה", "בסתם"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 6).take 7 = ["ואיזהו", "נצל", "בשר", "המת", "שקרש", "ומוהל", "שהרתיח"]) ∧
    (netzel k true = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 37).take 10 = ["אי", "קרש", "מוהל", "הוא", "לא", "קרש", "דלמא", "כיחו", "וניעו", "הוא"]) ∧
    (netzel true c = true ∧ netzel false false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CongealedFluidOfTheDead
