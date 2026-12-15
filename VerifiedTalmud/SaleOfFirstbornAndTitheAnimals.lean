import VerifiedTalmud.Catalog
/-! 13a:11–14. Compare firstborn and tithe animals in the stated baraita, keeping sale distinct from redemption. Encode Rava’s proposed scope and preserve the unresolved question about wording. -/
namespace Talmud.SaleOfFirstbornAndTitheAnimals
open Catalog

def paragraph11 : List String := ["כדתניא", "בבכור", "נאמר", "לא", "תפדה", "ונמכר", "תם", "חי", "ובעל", "מום", "חי", "ושחוט", "במעשר", "נאמר", "לא", "יגאל", "ואינו", "נמכר", "לא", "חי", "ולא", "שחוט", "לא", "תם", "ולא", "בעל", "מום"]
def paragraph12 : List String := ["הא", "בבכור", "בלבד", "קאמר", "קשיא"]
def paragraph13 : List String := ["רבא", "אמר", "מאי", "נכסים", "שאין", "בהן", "מעילה", "נכסים", "שאין", "בהן", "דין", "מעילה", "ומאי", "נינהו", "דהדיוט"]
def paragraph14 : List String := ["וליתני", "דהדיוט", "קשיא"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev sale (firstborn live blemished : Bool) := firstborn && (live || blemished)
abbrev outsideMisuseLaw (ordinary : Bool) := ordinary

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 32).take 1 = ["רבא"]) else
  false

theorem textualCase (l b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 1).take 11 = ["בבכור", "נאמר", "לא", "תפדה", "ונמכר", "תם", "חי", "ובעל", "מום", "חי", "ושחוט"] ∧
     (words.drop 12).take 15 = ["במעשר", "נאמר", "לא", "יגאל", "ואינו", "נמכר", "לא", "חי", "ולא", "שחוט", "לא", "תם", "ולא", "בעל", "מום"]) ∧
    (sale true l b ≠ sale false l b ↔ (l || b) = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases b <;> decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 32).take 15 = ["רבא", "אמר", "מאי", "נכסים", "שאין", "בהן", "מעילה", "נכסים", "שאין", "בהן", "דין", "מעילה", "ומאי", "נינהו", "דהדיוט"] ∧
     (words.drop 47).take 3 = ["וליתני", "דהדיוט", "קשיא"]) ∧
    (outsideMisuseLaw o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.SaleOfFirstbornAndTitheAnimals
