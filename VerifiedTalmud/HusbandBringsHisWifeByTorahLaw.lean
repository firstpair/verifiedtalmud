import VerifiedTalmud.Catalog
/-! 7a:13–14. The flags mark that we follow Rabbi Yehuda and that the Sages’ rule of two escorting scholars applies. By Torah law the husband alone brings his wife; the first tanna adds the escorts, and Rabbi Yehuda, as the following lines explain, does not. The flag marks that the a fortiori was refuted. He first gave the a fortiori; when they refuted it he gave the verse, so two arguments were offered in all. -/
namespace Talmud.HusbandBringsHisWifeByTorahLaw
open Catalog

def paragraph13 : List String := ["ר'", "יהודה", "אומר", "מן", "התורה", "האיש", "מביא", "את", "אשתו", "אל", "הכהן", "שנא'", "והביא", "האיש", "את", "אשתו"]
def paragraph14 : List String := ["אמר", "להו", "קל", "וחומר", "ברישא", "ופרכוה", "והדר", "אמר", "להו", "קרא"]

def words : List String := paragraph13 ++ paragraph14
abbrev husbandAlone (yehudahView rabbinicEscort : Bool) : Bool := yehudahView || !rabbinicEscort
abbrev argumentsGiven (refuted : Bool) : Nat := if refuted then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (y e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 8 = ["מן", "התורה", "האיש", "מביא", "את", "אשתו", "אל", "הכהן"]) ∧
    (husbandAlone y e = false ↔ y = false ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 8 = ["קל", "וחומר", "ברישא", "ופרכוה", "והדר", "אמר", "להו", "קרא"]) ∧
    (argumentsGiven r = 2 ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.HusbandBringsHisWifeByTorahLaw
