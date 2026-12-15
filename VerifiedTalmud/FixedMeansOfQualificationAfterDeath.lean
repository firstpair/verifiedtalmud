import VerifiedTalmud.Catalog
/-! 4b:13. Fixed means the only offering that can render the person fit. Track whether a proposed example meets both conditions. Use Rabbi Yirmeya’s reported nonfixed classification without treating every nonfixed offering as permitted. -/
namespace Talmud.FixedMeansOfQualificationAfterDeath
open Catalog

def words : List String := ["אמר", "רב", "פפא", "הכי", "קא", "אמר", "ר'", "ירמיה", "לא", "מצינו", "הכשר", "קבוע", "דבא", "לאחר", "מיתה", "ודנזיר", "הכשר", "שאינו", "קבוע", "הוא"]

abbrev counterexample (fixed afterDeath : Bool) := fixed && afterDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 6).take 2 = ["ר'", "ירמיה"]) else
  false

theorem textualCase (f d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 15 = ["אמר", "רב", "פפא", "הכי", "קא", "אמר", "ר'", "ירמיה", "לא", "מצינו", "הכשר", "קבוע", "דבא", "לאחר", "מיתה"]) ∧
    (counterexample f d = true ↔ f = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 15).take 5 = ["ודנזיר", "הכשר", "שאינו", "קבוע", "הוא"]) ∧
    (counterexample false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FixedMeansOfQualificationAfterDeath
