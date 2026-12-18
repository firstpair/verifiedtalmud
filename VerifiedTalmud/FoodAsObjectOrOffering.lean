import VerifiedTalmud.Catalog
/-! 52a:25. Rabbi Yohanan asks Rabbi Yannai about food presented as an offering at 52a:23. The proposed alternative treats the food itself as the object of worship. Track which question remains pending. Restrict the comparison to the two axes at 52a:23–25. Utensils and the object itself are set aside. The offering question remains unresolved at 52b:1. -/
namespace Talmud.FoodAsObjectOrOffering
open Catalog

def words : List String := ["ותיבעי", "ליה", "עבודת", "כוכבי'", "גופה", "עבודת", "כוכבים", "גופה", "לא", "מיבעיא", "ליה"]

def context52ap23 : List String := ["בעי", "מיניה", "ר'", "יוחנן", "מר'", "ינאי", "תקרובת", "עבודת", "כוכבים", "של", "אוכלים", "מהו", "מי", "מהניא", "להו", "ביטול", "לטהרינהו", "מטומאה", "או", "לא"]
abbrev pending2117 (food offering : Bool) := food && offering
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context52ap23.drop 2).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-yannai» then decide ((context52ap23.drop 4).take 2 = ["מר'", "ינאי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 0).take 5 = ["ותיבעי", "ליה", "עבודת", "כוכבי'", "גופה"]) ∧
    (pending2117 f true ≠ pending2117 f false ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 5).take 6 = ["עבודת", "כוכבים", "גופה", "לא", "מיבעיא", "ליה"]) ∧
    (pending2117 f o = false ↔ f = false ∨ o = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases o <;> decide

end Talmud.FoodAsObjectOrOffering
