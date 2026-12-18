import VerifiedTalmud.Catalog
/-! 115b:1. Rabbi Elazar reports Rav Oshaya’s rule at 115a:9: whatever is dipped in liquid requires washing. Rav Pappa infers that the lettuce must be submerged. The reply grounds the washing in the possibility of submerging. The hands would not touch the liquid only if submerging is neither required nor possible. -/
namespace Talmud.WashingAndSubmergingTheLettuce
open Catalog

def words : List String := ["צריך", "לשקועיה", "בחרוסת", "משום", "קפא", "דאי", "ס\"ד", "לא", "צריך", "לשקועיה", "נטילת", "ידים", "למה", "לי", "הא", "לא", "נגע", "ודילמא", "לעולם", "אימא", "לך", "לא", "צריך", "לשקועיה", "וקפא", "מריחא", "מיית", "אלא", "למה", "לי", "נטילת", "ידים", "דילמא", "משקעו", "ליה"]

def context115ap9 : List String := ["אמר", "רבי", "אלעזר", "אמר", "רב", "אושעיא", "כל", "שטיבולו", "במשקה", "צריך", "נטילת", "ידים", "אמר", "רב", "פפא", "שמע", "מינה", "האי", "חסא"]
abbrev washing2157 (mustSubmerge maySubmerge : Bool) := mustSubmerge || maySubmerge
def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((context115ap9.drop 1).take 2 = ["רבי", "אלעזר"]) else
  if p = «rav-hoshaya» then decide ((context115ap9.drop 4).take 2 = ["רב", "אושעיא"]) else
  if p = «rav-pappa» then decide ((context115ap9.drop 13).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 32).take 3 = ["דילמא", "משקעו", "ליה"]) ∧
    (washing2157 m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m s : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 10).take 7 = ["נטילת", "ידים", "למה", "לי", "הא", "לא", "נגע"]) ∧
    (washing2157 m s = false ↔ m = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> decide

end Talmud.WashingAndSubmergingTheLettuce
