import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 50b:1. Nedarim 50a:6 introduces Rabbi Akiva’s six sources. Count each final donor once. Turnus Rufus identifies his wife, who is the donor. Require at least one entry for the wife of Turnus Rufus and one for Ketia bar Shalom. Count sources rather than sums of money. -/
namespace Talmud.TheLastTwoSourcesOfAkivasWealth
open Catalog

def words : List String := ["ומן", "אשתו", "של", "טורנוסרופוס", "ומן", "קטיעא", "בר", "שלום:"]

def context50ap6 : List String := ["מן", "שית", "מילי", "איעתר", "רבי", "עקיבא", "מן", "כלבא", "שבוע", "מן", "אילא", "דספינתא", "דכל", "ספינתא", "עבדין", "ליה", "מין", "עינא", "זימנא", "חדא", "אנשיוה", "על", "כיף", "ימא", "אתא", "הוא", "אשכחיה"]
def context50bp1 : List String := ["ומן", "אשתו", "של", "טורנוסרופוס", "ומן", "קטיעא", "בר", "שלום:"]
abbrev six2072 (earlier wife ketia : Nat) := earlier + wife + ketia = 6
def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context50ap6.drop 4).take 2 = ["רבי", "עקיבא"]) else
  if p = «wife-of-turnus-rufus» then decide ((context50bp1.drop 1).take 3 = ["אשתו", "של", "טורנוסרופוס"]) else
  if p = «turnus-rufus» then decide ((context50bp1.drop 3).take 1 = ["טורנוסרופוס"]) else
  if p = «ketiya-b-shalom» then decide ((context50bp1.drop 5).take 3 = ["קטיעא", "בר", "שלום:"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «wife-of-turnus-rufus» = true ∧
     inPassage «turnus-rufus» = true ∧
     inPassage «ketiya-b-shalom» = true ∧
     (words.drop 0).take 8 = ["ומן", "אשתו", "של", "טורנוסרופוס", "ומן", "קטיעא", "בר", "שלום:"]) ∧
    (six2072 n 1 1 ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  unfold six2072
  omega

theorem consequence (w k : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «wife-of-turnus-rufus» = true ∧
     inPassage «turnus-rufus» = true ∧
     inPassage «ketiya-b-shalom» = true ∧
     (words.drop 1).take 3 = ["אשתו", "של", "טורנוסרופוס"] ∧
     (words.drop 5).take 3 = ["קטיעא", "בר", "שלום:"]) ∧
    (0 < w → 0 < k → six2072 4 w k → w = 1 ∧ k = 1) := by
  refine ⟨by decide, ?_⟩
  unfold six2072
  omega

end Talmud.TheLastTwoSourcesOfAkivasWealth
