import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19a:6–7. At 19a:5 Rav Ashi asks Rav Kahana about Rava’s post requirement. The alternative here describes a projection flush on the inside. Compare accepting and rejecting an exterior projection with all other requirements represented by a separate flag. -/
namespace Talmud.TheOutsideFaceOfThePortico
open Catalog

def paragraph6 : List String := ["אי", "נמי", "נראה", "מבחוץ", "ושוה", "מבפנים"]
def paragraph7 : List String := ["דאתמר", "נראה", "מבחוץ", "ושוה", "מבפנים", "נידון", "משום", "לחי", "ולחי", "היינו", "פצימין:"]

def words : List String := paragraph6 ++ paragraph7
def context19ap5 : List String := ["רב", "אשי", "אשכחיה", "לרב", "כהנא", "דקא", "מסכך", "על", "גבי", "אכסדרה", "שאין", "לה", "פצימין", "אמר", "ליה", "לא", "סבר", "מר", "הא", "דאמר", "רבא", "יש", "לה", "פצימין", "כשרה", "אין", "לה", "פצימין", "פסולה", "אחוי", "ליה", "נראה", "מבפנים", "ושוה", "מבחוץ"]
abbrev post2023 (inside outsideFace : Bool) := inside || outsideFace
def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context19ap5.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context19ap5.drop 3).take 2 = ["לרב", "כהנא"]) else
  if p = «rava» then decide ((context19ap5.drop 20).take 1 = ["רבא"]) else
  false

theorem textualCase (i o : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 4 = ["נראה", "מבחוץ", "ושוה", "מבפנים"]) ∧
    (post2023 i o ≠ i ↔ i = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases o <;> decide

theorem consequence (rest i o : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rava» = true ∧
     (words.drop 11).take 6 = ["נידון", "משום", "לחי", "ולחי", "היינו", "פצימין:"]) ∧
    ((rest && post2023 i o) ≠ (rest && i) ↔ rest = true ∧ i = false ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases rest <;> cases i <;> cases o <;> decide

end Talmud.TheOutsideFaceOfThePortico
