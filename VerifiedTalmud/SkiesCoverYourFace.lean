import VerifiedTalmud.Catalog
/-! 25a:15–16. The first flag marks a decreed fast, the second that the people direct their minds together. Count his calls: after the first the sky stayed clear; after he said how brazen the sky is, it covered itself and rain came. -/
namespace Talmud.SkiesCoverYourFace
open Catalog

def paragraph15 : List String := ["ר'", "חמא", "בר", "חנינא", "גזר", "תעניתא", "ולא", "אתא", "מיטרא", "אמרו", "ליה", "והא", "רבי", "יהושע", "בן", "לוי", "גזר", "תעניתא", "ואתי", "מיטרא", "אמר", "להו", "הא", "אנא", "הא", "בר", "ליואי", "אמרו", "ליה", "דניתי", "וניכוין", "דעתין", "איפשר", "דתברי", "ציבורא", "לבייהו", "דאתי", "מיטרא", "בעון", "רחמי", "ולא", "אתי", "מיטרא"]
def paragraph16 : List String := ["אמר", "להו", "ניחא", "לכו", "שיבא", "מטר", "בשבילנו", "אמרו", "ליה", "הן", "אמר", "רקיע", "רקיע", "כסי", "פניך", "לא", "איכסי", "אמר", "כמה", "עזין", "פני", "רקיע", "איכסי", "ואתא", "מיטרא"]

def words : List String := paragraph15 ++ paragraph16
abbrev rainCame (fastDecreed unitedIntent : Bool) := fastDecreed && unitedIntent
abbrev covered (calls : Nat) : Bool := decide (2 ≤ calls)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 1).take 4 = ["חמא", "בר", "חנינא", "גזר"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 13).take 4 = ["יהושע", "בן", "לוי", "גזר"]) else
  false

theorem textualCase (f u : Bool) :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 29).take 3 = ["דניתי", "וניכוין", "דעתין"]) ∧
    (rainCame f u = true ↔ (f = true ∧ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases u <;> decide

theorem consequence  :
    (inPassage «rabbi-hama-b-r-hanina» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 54).take 4 = ["רקיע", "רקיע", "כסי", "פניך"]) ∧
    (covered 1 = false ∧ covered 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SkiesCoverYourFace
