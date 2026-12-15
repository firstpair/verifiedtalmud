import VerifiedTalmud.Catalog
/-! 29a:7. The flag marks the mishna’s limiting word “this is”. We act either by Rabban Gamliel or by the other Tanna (ר״א, left unnamed); Rabban Gamliel’s view is followed. The limiting word excludes Rabbi Yehoshua’s ruling that he must send away both women. -/
namespace Talmud.ExcludingRabbiYehoshuasView
open Catalog

def words : List String := ["גמ׳", "זו", "היא", "למעוטי", "מאי", "למעוטי", "הך", "דר'", "יהושע", "דלא", "עבדינן", "כוותיה", "אלא", "אי", "כר\"ג", "אי", "כר\"א"]

abbrev followed (p : Person) (thisIs : Bool) : Bool := !thisIs || decide (p = «rabban-gamliel»)
abbrev excludedBy (p : Person) (thisIs : Bool) : Bool := thisIs && decide (p = «rabbi-yehoshua-b-hananyah»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 7).take 2 = ["דר'", "יהושע"]) else
  if p = «rabban-gamliel» then decide ((words.drop 14).take 1 = ["כר\"ג"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 12).take 3 = ["אלא", "אי", "כר\"ג"]) ∧
    (followed «rabban-gamliel» t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 5).take 4 = ["למעוטי", "הך", "דר'", "יהושע"]) ∧
    (excludedBy «rabbi-yehoshua-b-hananyah» t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ExcludingRabbiYehoshuasView
