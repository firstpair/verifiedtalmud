import VerifiedTalmud.Catalog
/-! 1:2:6. Rabbi Yose distinguishes death before the day from death after it. With distinct dates these alternatives exhaust the comparison. In the analogy to a suspended guilt offering, the result changes between two death dates if the day intervenes. The boundary of the day itself is left out. -/
namespace Talmud.AtonementBeforeDeath
open Catalog

def words : List String := ["אִם", "כֵּן", "מַה", "הוֹעִיל", "לוֹ", "יוֹם", "הַכִּיפּוּרִים.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "נַעֲשִׂית", "לוֹ", "יוֹם", "הַכִּיפּוּרִים", "כְּאָשָׁם", "תָּלוּי.", "מֵת", "לִפְנֵי", "יוֹם", "הַכִּיפּוּרִים", "עֲוֹנָה", "בָהּ.", "אַחַר", "יוֹם", "הַכִּיפּוּרִים", "כְּבָר", "כִּיפֵּר."]

def intervenes (day death : Nat) := day < death

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 8).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (k d : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 18).take 11 = ["מֵת", "לִפְנֵי", "יוֹם", "הַכִּיפּוּרִים", "עֲוֹנָה", "בָהּ.", "אַחַר", "יוֹם", "הַכִּיפּוּרִים", "כְּבָר", "כִּיפֵּר."]) ∧
    (k ≠ d → (¬ intervenes k d ↔ d < k)) := by
  refine ⟨by decide, ?_⟩
  unfold intervenes
  omega

theorem consequence (a k b : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 12).take 6 = ["נַעֲשִׂית", "לוֹ", "יוֹם", "הַכִּיפּוּרִים", "כְּאָשָׁם", "תָּלוּי."]) ∧
    (a < b → a ≠ k → b ≠ k → ((¬ intervenes k a ∧ intervenes k b) ↔ a < k ∧ k < b)) := by
  refine ⟨by decide, ?_⟩
  unfold intervenes
  omega

end Talmud.AtonementBeforeDeath
