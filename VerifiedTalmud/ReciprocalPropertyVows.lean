import VerifiedTalmud.Catalog
/-! 13:2:5. Ulla bar Yishmael reports Rabbi Yitzḥak’s reciprocal case. Treating payment and waiving the fee as benefits in opposite directions, neither is available only under both restrictions. A single restriction leaves exactly one of the two routes available under the proposed account. -/
namespace Talmud.ReciprocalPropertyVows
open Catalog

def words : List String := ["וְלֹא", "נִיכְסֵי", "הַמַּחֲזִיר", "הֵן", "שֶׁהֵן", "אֲסוּרִין", "לְבַעַל", "הַפָּרָה.", "עוּלָּא", "בַּר", "יִשְׁמָעֵאל", "בְּשֵׁם", "רִבִּי", "יִצְחָק.", "כְּשֶׁהָיוּ", "נְכָסָיו", "שֶׁלָּזֶה", "אֲסוּרִין", "לָזֶה", "וּנְכָסָיו", "שֶׁלָּזֶה", "אֲסוּרִין", "לָזֶה."]

def canPay (ownerToFinder : Bool) := !ownerToFinder
def mayForgo (finderToOwner : Bool) := !finderToOwner

def inPassage (p : Person) : Bool :=
  if p = «ulla-bar-yishmael» then decide ((words.drop 8).take 3 = ["עוּלָּא", "בַּר", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 13).take 1 = ["יִצְחָק."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «ulla-bar-yishmael» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 14).take 9 = ["כְּשֶׁהָיוּ", "נְכָסָיו", "שֶׁלָּזֶה", "אֲסוּרִין", "לָזֶה", "וּנְכָסָיו", "שֶׁלָּזֶה", "אֲסוּרִין", "לָזֶה."]) ∧
    ((canPay a = false ∧ mayForgo b = false) ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «ulla-bar-yishmael» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 8 = ["וְלֹא", "נִיכְסֵי", "הַמַּחֲזִיר", "הֵן", "שֶׁהֵן", "אֲסוּרִין", "לְבַעַל", "הַפָּרָה."]) ∧
    (canPay a ≠ mayForgo b ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ReciprocalPropertyVows
