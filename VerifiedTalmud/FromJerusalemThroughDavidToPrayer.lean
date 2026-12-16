import VerifiedTalmud.Catalog
/-! 18a:1. Hosea connects return with seeking David. Read the numbers as positions in the blessing sequence. Isaiah supplies the second connection. Since the kingdom blessing intervenes, hearing prayer must be at least two places later. -/
namespace Talmud.FromJerusalemThroughDavidToPrayer
open Catalog

def words : List String := ["(הושע", "ג,", "ה)", "אחר", "ישובו", "בני", "ישראל", "ובקשו", "את", "ה'", "אלהיהם", "ואת", "דוד", "מלכם", "וכיון", "שבא", "דוד", "באתה", "תפלה", "שנאמר", "(ישעיהו", "נו,", "ז)", "והביאותים", "אל", "הר", "קדשי", "ושמחתים", "בבית", "תפלתי"]

abbrev sequence109 (jerusalem david prayer : Nat) := jerusalem < david ∧ david < prayer

def inPassage (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((words.drop 0).take 1 = ["(הושע"]) else
  if p = «king-david» then decide ((words.drop 12).take 1 = ["דוד"]) else
  if p = «isaiah» then decide ((words.drop 20).take 1 = ["(ישעיהו"]) else
  false

theorem textualCase (j d p : Nat) :
    (inPassage «hoshea-(the-prophet)» = true ∧
     inPassage «king-david» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 3).take 11 = ["אחר", "ישובו", "בני", "ישראל", "ובקשו", "את", "ה'", "אלהיהם", "ואת", "דוד", "מלכם"]) ∧
    (sequence109 j d p → ¬ d ≤ j) := by
  refine ⟨by decide, ?_⟩
  unfold sequence109
  omega

theorem consequence (j d p : Nat) :
    (inPassage «hoshea-(the-prophet)» = true ∧
     inPassage «king-david» = true ∧
     inPassage «isaiah» = true ∧
     (words.drop 14).take 5 = ["וכיון", "שבא", "דוד", "באתה", "תפלה"] ∧
     (words.drop 27).take 3 = ["ושמחתים", "בבית", "תפלתי"]) ∧
    (sequence109 j d p → j + 2 ≤ p) := by
  refine ⟨by decide, ?_⟩
  unfold sequence109
  omega

end Talmud.FromJerusalemThroughDavidToPrayer
