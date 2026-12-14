import VerifiedTalmud.Catalog
/-! 2:6:5. The flags say the law follows Rabbi Eliezer there and here. The answer extends the rule to every matter, which includes the present one. -/
namespace Talmud.LikeEliezerInAllThings
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "מָנָא", "קוֹמֵי", "רִבִּי", "יָסֵא", "הֵיךְ", "מַה", "דְתֵימַר", "תַּמָּן", "הֲלָכָה", "כְּרִבִּי", "לִיעֶזֶר.", "וָכָא", "הֲלָכָה", "כְּרִבִּי", "לִיעֶזֶר.", "אָמַר", "לֵיהּ", "וּלְכָל", "דָּבָר."]

abbrev follows (there here : Bool) := there && here

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 1 = ["לִיעֶזֶר."]) else
  false

theorem textualCase (t h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 4 = ["וָכָא", "הֲלָכָה", "כְּרִבִּי", "לִיעֶזֶר."]) ∧
    (follows t h = true ↔ t = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases h <;> decide

theorem consequence (everywhere here : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 2 = ["וּלְכָל", "דָּבָר."]) ∧
    ((everywhere = true → here = true) → everywhere = true → here = true) := by
  refine ⟨by decide, ?_⟩
  cases everywhere <;> cases here <;> decide

end Talmud.LikeEliezerInAllThings
