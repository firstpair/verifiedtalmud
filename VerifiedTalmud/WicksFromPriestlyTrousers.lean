import VerifiedTalmud.Catalog
/-! 5:3:3. Meanings: 1 made into wicks (Rebbi Ḥaggai, before Rebbi Yose), 0 unexplained. Rebbi Yose of the Amoraic discussion is identified with rabbi-yose-b-zevida by the project’s convention, an assumed identification. The first flag marks worn-out cloth, the second priestly trousers and belts (the mishna). Wicks were twisted from worn priestly garments. -/
namespace Talmud.WicksFromPriestlyTrousers
open Catalog

def words : List String := ["מָהוּ", "מַפְקְִיעִין.", "תִּירְגֵּם", "רִבִּי", "חַגַּיי", "קוֹמֵי", "רִבִּי", "יוֹסֵה.", "מַפְשִׁילִים."]

abbrev meaning (p : Person) : Nat := if p = «rabbi-haggai» then 1 else 0
abbrev usable (worn priestly : Bool) : Bool := worn && priestly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 2).take 3 = ["תִּירְגֵּם", "רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 5).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵה."]) else
  false

theorem textualCase  :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 0).take 5 = ["מָהוּ", "מַפְקְִיעִין.", "תִּירְגֵּם", "רִבִּי", "חַגַּיי"]) ∧
    (meaning «rabbi-haggai» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w p : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 5).take 4 = ["קוֹמֵי", "רִבִּי", "יוֹסֵה.", "מַפְשִׁילִים."]) ∧
    (usable w p = true ↔ (w = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases p <;> decide

end Talmud.WicksFromPriestlyTrousers
