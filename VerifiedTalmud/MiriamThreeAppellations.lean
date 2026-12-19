import VerifiedTalmud.Catalog
/-! 12a:7. The exposition about Miriam in 12a:6 continues with rivalry and a face bright as noon. The names are interpreted as epithets here. Only Ethnan is linked to a gift brought to one’s wife. -/
namespace Talmud.MiriamThreeAppellations
open Catalog

def words : List String := ["(דברי", "הימים", "א", "ד,", "ז)", "ובני", "חלאה", "צרת", "וצהר", "ואתנן", "צרת", "שנעשית", "צרה", "לחברותיה", "צהר", "שהיו", "פניה", "דומין", "כצהרים", "אתנן", "שכל", "הרואה", "אותה", "מוליך", "אתנן", "לאשתו"]

def context12ap6 : List String := ["היו", "שתי", "נשים", "נעשה", "מרים", "כשתי", "נשים", "חלאה", "ונערה", "לא", "חלאה", "ונערה", "הואי", "אלא", "בתחילה", "חלאה", "ולבסוף", "נערה"]
inductive Epithet where
  | tzeret | zohar | ethnan
  deriving DecidableEq
inductive Image where
  | rival | noon | gift
  deriving DecidableEq
def gloss : Epithet → Image
  | .tzeret => .rival
  | .zohar => .noon
  | .ethnan => .gift
def inPassage (p : Person) : Bool :=
  if p = «miriam» then decide ((context12ap6.drop 4).take 1 = ["מרים"]) else
  false

theorem textualCase  :
    (inPassage «miriam» = true ∧
     (words.drop 10).take 4 = ["צרת", "שנעשית", "צרה", "לחברותיה"] ∧
     (words.drop 14).take 5 = ["צהר", "שהיו", "פניה", "דומין", "כצהרים"]) ∧
    (gloss .tzeret = .rival ∧ gloss .zohar = .noon) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Epithet) :
    (inPassage «miriam» = true ∧
     (words.drop 19).take 7 = ["אתנן", "שכל", "הרואה", "אותה", "מוליך", "אתנן", "לאשתו"]) ∧
    (gloss e = .gift ↔ e = .ethnan) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MiriamThreeAppellations
