import VerifiedTalmud.Catalog
/-! 21b:6. Begin one dinar short. For a positive second portion, splitting an eligible gift reduces the amount received exactly when the first portion is positive. Reassess eligibility before each transfer. For donors offering one dinar and a larger amount, reversing the order changes the total exactly when initial assets fall short of two hundred by at most the larger gift. -/
namespace Talmud.AbahuAndTheFinalDinar
open Catalog

def words : List String := ["היכי", "דמי", "רשע", "ערום", "אמר", "רבי", "יוחנן", "זה", "המטעים", "דבריו", "לדיין", "קודם", "שיבא", "בעל", "דין", "חברו", "ר'", "אבהו", "אומר", "זה", "הנותן", "דינר", "לעני", "להשלים", "לו", "מאתים", "זוז", "דתנן", "מי", "שיש", "לו", "מאתים", "זוז", "לא", "יטול", "לקט", "שכחה", "ופאה", "ומעשר", "עני", "היה", "לו", "מאתים", "חסר", "דינר", "אפילו", "אלף", "נותנין", "לו", "כאחת", "הרי", "זה", "יטול"]

def received (assets gift : Nat) := if assets < 200 then gift else 0

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 17).take 1 = ["אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 6 = ["דינר", "לעני", "להשלים", "לו", "מאתים", "זוז"] ∧
     (words.drop 40).take 5 = ["היה", "לו", "מאתים", "חסר", "דינר"] ∧
     (words.drop 45).take 5 = ["אפילו", "אלף", "נותנין", "לו", "כאחת"]) ∧
    (received 199 (a+b) > received 199 a + received (199+received 199 a) b ↔ 0 < a ∧ 0 < b) := by
  refine ⟨by decide, ?_⟩
  unfold received; repeat' first | omega | split

theorem consequence (n g : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 28).take 7 = ["מי", "שיש", "לו", "מאתים", "זוז", "לא", "יטול"] ∧
     (words.drop 23).take 4 = ["להשלים", "לו", "מאתים", "זוז"]) ∧
    (1 < g → (received n 1 + received (n+received n 1) g ≠ received n g + received (n+received n g) 1 ↔ n < 200 ∧ 200 ≤ n+g)) := by
  refine ⟨by decide, ?_⟩
  unfold received; repeat' first | omega | split

end Talmud.AbahuAndTheFinalDinar
