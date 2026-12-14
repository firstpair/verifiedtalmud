import VerifiedTalmud.Catalog
/-! 13b:10. First flag: the tax is taken on every sale; second: the householder sells regularly. Rabbi Abba son of Rabbi Ḥiyya bar Abba says that Rabbi Yoḥanan would then forbid buying even from a householder. They bought from a householder who does not sell regularly, whose sale pays no tax. -/
namespace Talmud.TaxAtTheFairOfTyre
open Catalog

def words : List String := ["א\"ר", "אבא", "בריה", "דר'", "חייא", "בר", "אבא", "אילמלא", "היה", "ר'", "יוחנן", "הא", "זימנא", "באתרא", "דקא", "שקלי", "מיכסא", "אפי'", "מבעה\"ב", "הוה", "אסר", "אלא", "אינהו", "היכי", "זבון", "מבעה\"ב", "שאינו", "קבוע", "זבון:"]

abbrev mayBuy (taxOnAll regularSeller : Bool) : Bool := !(taxOnAll && regularSeller)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((words.drop 1).take 6 = ["אבא", "בריה", "דר'", "חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 4 = ["באתרא", "דקא", "שקלי", "מיכסא"]) ∧
    (mayBuy true true = false ∧ mayBuy false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 2 = ["שאינו", "קבוע"]) ∧
    (mayBuy t false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TaxAtTheFairOfTyre
