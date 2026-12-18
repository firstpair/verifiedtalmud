import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! Sotah 42b:8–9. SOURCE: Rav Hisda's roster and Rava's interpretation.
MODEL: local reading of the two numeral forms and the five tokens in the roster.
The final place name belongs with Ishbi. No individual pairing is asserted. -/
namespace Talmud.FourTears
open Catalog

def namesInVerse : List String := ["סף", "ומדון", "גלית", "וישבי", "בנוב"]
def words : List String := ["ארבע", "דמעות", "שהורידה", "ערפה", "על", "חמותה", "זכתה", "ויצאו", "ממנה", "ארבעה", "גבורים"]

def countWord (s : String) : Nat :=
  if s = "ארבע" ∨ s = "ארבעה" then 4 else 0
def proposed (speaker subject : Person) (n : Nat) :=
  speaker = «rava» ∧ subject = «orpah» ∧
  n = countWord (words[0]?.getD "") ∧ n = countWord (words[9]?.getD "")

def roster (speaker : Person) (xs : List String) :=
  speaker = «rav-chisda» ∧ xs = ["סף","ומדון","גלית","וישבי","בנוב"]

def attribution8 : List String := ["(שמואל", "ב", "כא,", "כב)", "ואת", "ארבעת", "אלה", "יולדו", "להרפה", "בגת", "ויפלו", "ביד", "דוד", "וביד", "עבדיו", "מאי", "נינהו", "אמר", "רב", "חסדא", "סף", "ומדון", "גלית", "וישבי", "בנוב"]
def attribution9 : List String := ["ויפלו", "ביד", "דוד", "וביד", "עבדיו", "דכתיב", "(רות", "א,", "יד)", "ותשק", "ערפה", "לחמותה", "ורות", "דבקה", "בה", "אמר", "רבי", "יצחק", "אמר", "הקדוש", "ברוך", "הוא", "יבואו", "בני", "הנשוקה", "ויפלו", "ביד", "בני", "הדבוקה", "דרש", "רבא", "בשכר", "ארבע", "דמעות", "שהורידה", "ערפה", "על", "חמותה", "זכתה", "ויצאו", "ממנה", "ארבעה", "גבורים", "שנאמר", "(רות", "א,", "יד)", "ותשאנה", "קולן", "ותבכינה", "עוד"]

def participant (p : Person) : Bool :=
  if p = «saph-of-gath» then decide ((attribution8.drop 20).take 1 = ["סף"]) else
  if p = «madon-of-gath» then decide ((attribution8.drop 21).take 1 = ["ומדון"]) else
  if p = «goliath» then decide ((attribution8.drop 22).take 1 = ["גלית"]) else
  if p = «yishbi» then decide ((attribution8.drop 23).take 2 = ["וישבי", "בנוב"]) else
  if p = «rav-chisda» then decide ((attribution8.drop 18).take 2 = ["רב", "חסדא"]) else
  if p = «king-david» then decide ((attribution9.drop 2).take 1 = ["דוד"]) else
  if p = «ruth» then decide ((attribution9.drop 12).take 1 = ["ורות"]) else
  if p = «rabbi-yitzhak» then decide ((attribution9.drop 16).take 2 = ["רבי", "יצחק"]) else
  false

def fourNames : List Person := [«saph-of-gath»,«madon-of-gath»,«goliath»,«yishbi»]

theorem numeral (n : Nat) : (participant «king-david» = true ∧
     participant «ruth» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (proposed «rava» «orpah» n ↔ n = 4) := by
  refine ⟨by decide, ?_⟩
  have a : countWord (words[0]?.getD "") = 4 := by decide
  have b : countWord (words[9]?.getD "") = 4 := by decide
  simp [proposed, a, b]

theorem place : (fourNames.Nodup ∧ fourNames.length = 4 ∧ participant «saph-of-gath» = true ∧
     participant «madon-of-gath» = true ∧
     participant «goliath» = true ∧
     participant «yishbi» = true ∧
     participant «rav-chisda» = true) ∧
    (roster «rav-chisda» namesInVerse) := by
  refine ⟨by decide, ?_⟩
  unfold roster; decide

theorem excess (n : Nat) (h : proposed «rava» «orpah» n) (xs : List String)
    (r : roster «rav-chisda» xs) : (fourNames.Nodup ∧ fourNames.length = 4 ∧ participant «saph-of-gath» = true ∧
     participant «madon-of-gath» = true ∧
     participant «goliath» = true ∧
     participant «yishbi» = true ∧
     participant «rav-chisda» = true ∧
     participant «king-david» = true ∧
     participant «ruth» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (xs.length = n + 1) := by
  refine ⟨by decide, ?_⟩
  rw [r.2, (numeral _).2.mp h]
  rfl

theorem naive : (fourNames.Nodup ∧ fourNames.length = 4 ∧ participant «saph-of-gath» = true ∧
     participant «madon-of-gath» = true ∧
     participant «goliath» = true ∧
     participant «yishbi» = true ∧
     participant «rav-chisda» = true ∧
     participant «king-david» = true ∧
     participant «ruth» = true ∧
     participant «rabbi-yitzhak» = true) ∧
    (¬proposed «rava» «orpah» namesInVerse.length) := by
  refine ⟨by decide, ?_⟩
  rw [(numeral _).2]
  decide

end Talmud.FourTears
