import VerifiedTalmud.Catalog
/-! 51b:9. Fix the placement specified by the mishna and enumerate only its examples. Grapes and wreaths stand for the specified arrangements. The wider altar analogy can cover additional objects outside this list. -/
namespace Talmud.ThingsFoundAtTheHeadOfMercury
open Catalog

def words : List String := ["מתני׳", "מצא", "בראשו", "מעות", "כסות", "או", "כלים", "הרי", "אלו", "מותרין", "פרכילי", "ענבים", "ועטרות", "של", "שבלים", "ויינות", "ושמנים", "וסלתות", "וכל", "דבר", "שכיוצא", "בו", "קרב", "ע\"ג", "המזבח", "אסור:"]

inductive Item where | money | clothes | vessels | grapes | wreaths | wine | oil | flour deriving DecidableEq
abbrev permitted (i : Item) := i ∈ [Item.money,.clothes,.vessels]

theorem textualCase  :
    ((words.drop 3).take 7 = ["מעות", "כסות", "או", "כלים", "הרי", "אלו", "מותרין"]) ∧
    (permitted .money ∧ permitted .clothes ∧ permitted .vessels) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i : Item) :
    ((words.drop 10).take 8 = ["פרכילי", "ענבים", "ועטרות", "של", "שבלים", "ויינות", "ושמנים", "וסלתות"]) ∧
    (¬ permitted i ↔ i ∈ [Item.grapes,.wreaths,.wine,.oil,.flour]) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ThingsFoundAtTheHeadOfMercury
