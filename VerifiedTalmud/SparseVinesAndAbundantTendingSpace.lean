import VerifiedTalmud.Catalog
/-! 5:1:7. Treat vine scarcity and abundant tending areas as distinct qualitative conditions with no numerical cutoffs. Compare Jonah’s two descriptors with retaining only the first. -/
namespace Talmud.SparseVinesAndAbundantTendingSpace
open Catalog

def words : List String := ["וְאֵיזֶהוּ", "כֶרֶם", "דַּל.", "אָמַר", "רִבִּי", "יוֹנָה", "דַּל", "בִּגְפָנִים", "וְעָשִׁיר", "בַּעֲבוֹדוֹת."]

abbrev poorVineyard (fewVines ampleSpace : Bool) := fewVines && ampleSpace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 4).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false

theorem textualCase (v a : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 0).take 10 = ["וְאֵיזֶהוּ", "כֶרֶם", "דַּל.", "אָמַר", "רִבִּי", "יוֹנָה", "דַּל", "בִּגְפָנִים", "וְעָשִׁיר", "בַּעֲבוֹדוֹת."]) ∧
    (poorVineyard v a = true ↔ v = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases a <;> decide

theorem consequence (v a : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 6).take 4 = ["דַּל", "בִּגְפָנִים", "וְעָשִׁיר", "בַּעֲבוֹדוֹת."]) ∧
    (poorVineyard v a ≠ v ↔ v = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> cases a <;> decide

end Talmud.SparseVinesAndAbundantTendingSpace
