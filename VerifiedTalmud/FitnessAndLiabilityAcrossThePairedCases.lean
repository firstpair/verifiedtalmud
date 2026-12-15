import VerifiedTalmud.Catalog
/-! 78a:6–14. Fix same-day slaughter of parent and offspring. For the second animal distinguish ordinary outside from all other combinations. For the first animal compare the two mismatches between status and place. Count only the stated lashes. -/
namespace Talmud.FitnessAndLiabilityAcrossThePairedCases
open Catalog

def paragraph6 : List String := ["כיצד", "השוחט", "אותו", "ואת", "בנו", "חולין", "בחוץ", "שניהם", "כשרים", "והשני", "סופג", "את", "הארבעים"]
def paragraph7 : List String := ["קדשים", "בחוץ", "הראשון", "חייב", "כרת", "ושניהם", "פסולים", "ושניהם", "סופגים", "את", "הארבעים"]
def paragraph8 : List String := ["חולין", "בפנים", "שניהם", "פסולין", "והשני", "סופג", "את", "הארבעים", "קדשים", "בפנים", "הראשון", "כשר", "ופטור", "והשני", "סופג", "את", "הארבעים", "ופסול"]
def paragraph9 : List String := ["חולין", "וקדשים", "בחוץ", "הראשון", "כשר", "ופטור", "והשני", "סופג", "את", "הארבעים", "ופסול"]
def paragraph10 : List String := ["קדשים", "וחולין", "בחוץ", "הראשון", "חייב", "כרת", "ופסול", "והשני", "כשר", "ושניהם", "סופגים", "את", "הארבעים"]
def paragraph11 : List String := ["חולין", "וקדשים", "בפנים", "שניהם", "פסולין", "והשני", "סופג", "את", "הארבעים", "קדשים", "וחולין", "בפנים", "הראשון", "כשר", "ופטור", "והשני", "סופג", "את", "הארבעים", "ופסול"]
def paragraph12 : List String := ["חולין", "בחוץ", "ובפנים", "הראשון", "כשר", "ופטור", "והשני", "סופג", "את", "הארבעים", "ופסול"]
def paragraph13 : List String := ["קדשים", "בחוץ", "ובפנים", "הראשון", "חייב", "כרת", "ושניהם", "סופגים", "את", "הארבעים", "ושניהם", "פסולים"]
def paragraph14 : List String := ["חולין", "בפנים", "ובחוץ", "הראשון", "פסול", "ופטור", "והשני", "סופג", "את", "הארבעים", "וכשר", "קדשים", "בפנים", "ובחוץ", "הראשון", "כשר", "ופטור", "והשני", "סופג", "את", "הארבעים", "ופסול:"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev fit (sacred inside second : Bool) := (sacred == inside) && !(second && sacred)
abbrev lashes (sacred inside second : Bool) := second || (sacred && !inside)

theorem textualCase (s i : Bool) :
    ((words.drop 5).take 8 = ["חולין", "בחוץ", "שניהם", "כשרים", "והשני", "סופג", "את", "הארבעים"] ∧
     (words.drop 32).take 10 = ["קדשים", "בפנים", "הראשון", "כשר", "ופטור", "והשני", "סופג", "את", "הארבעים", "ופסול"]) ∧
    (lashes s i true = true ∧ (fit s i true = true ↔ s = false ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

theorem consequence (s i : Bool) :
    ((words.drop 53).take 9 = ["קדשים", "וחולין", "בחוץ", "הראשון", "חייב", "כרת", "ופסול", "והשני", "כשר"] ∧
     (words.drop 109).take 11 = ["חולין", "בפנים", "ובחוץ", "הראשון", "פסול", "ופטור", "והשני", "סופג", "את", "הארבעים", "וכשר"]) ∧
    ((fit s i false = false ∧ lashes s i false = false) ↔ s = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases i <;> decide

end Talmud.FitnessAndLiabilityAcrossThePairedCases
