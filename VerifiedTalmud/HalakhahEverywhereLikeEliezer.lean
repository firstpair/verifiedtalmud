import VerifiedTalmud.Catalog
/-! 5:11:5. The flags say that the law follows Rabbi Eliezer in the other context and in this one. The ruling in the other context is granted, so only the present context is open. -/
namespace Talmud.HalakhahEverywhereLikeEliezer
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "מָנִי", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "כְּמַה", "דַתְּ", "מַר", "תַּמָּן.", "הֲלָכָה", "כְרִבִּי", "לִיעֶזֶר.", "אוּף", "הָכָא", "הֲלָכָה", "כְרִבִּי", "לִיעֶזֶר.", "אָמַר", "לֵיהּ.", "וּלְכָל", "דִבָּה."]

abbrev follows (there here : Bool) := there && here

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 1 = ["לִיעֶזֶר."]) else
  false

theorem textualCase (t h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 5 = ["אוּף", "הָכָא", "הֲלָכָה", "כְרִבִּי", "לִיעֶזֶר."]) ∧
    (follows t h = true ↔ t = true ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 4 = ["כְּמַה", "דַתְּ", "מַר", "תַּמָּן."] ∧
     (words.drop 10).take 3 = ["הֲלָכָה", "כְרִבִּי", "לִיעֶזֶר."]) ∧
    (follows true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HalakhahEverywhereLikeEliezer
