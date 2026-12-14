import VerifiedTalmud.Catalog
/-! 16b:9–10. The first flag says the act is charity or kindness, the second selects Rabbi Ḥiyya’s reading. He applies the verse to charity done privately, not to Torah, which may be taught openly. No: the admonition came from the Nasi, which is different. The flags say Eretz Yisrael and a Nasi; the seven days of Eretz Yisrael and the one day of Babylonia come from the preceding passage. -/
namespace Talmud.HiddenCharityAndThirtyDays
open Catalog

def paragraph9 : List String := ["ור'", "חייא", "האי", "חמוקי", "ירכיך", "מאי", "עביד", "לה", "מוקי", "לה", "בצדקה", "ובגמילות", "חסדים"]
def paragraph10 : List String := ["אלמא", "נזיפה", "דידהו", "תלתין", "יומין", "נזיפת", "נשיא", "שאני"]

def words : List String := paragraph9 ++ paragraph10
abbrev mustBeHidden (charity hiyyaReading : Bool) : Bool := charity || !hiyyaReading
abbrev admonitionDays (eretzYisrael nasi : Bool) : Nat := if nasi then 30 else if eretzYisrael then 7 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 0).take 3 = ["ור'", "חייא", "האי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 8).take 5 = ["מוקי", "לה", "בצדקה", "ובגמילות", "חסדים"]) ∧
    (mustBeHidden true h = true ∧ mustBeHidden false true = false ∧ mustBeHidden false false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 18).take 3 = ["נזיפת", "נשיא", "שאני"]) ∧
    (admonitionDays true true = 30 ∧ admonitionDays true false = 7 ∧ admonitionDays false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HiddenCharityAndThirtyDays
