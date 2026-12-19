import VerifiedTalmud.Catalog
/-! 104a:1. Limit the comparison to fish, locusts and ordinary bovine meat, and to the wording of the mishnah. Both named exceptions remain available. Record cooking with milk, placing on the table with cheese, and inclusion in the vow. The matching outcomes for this sample do not merge the legal grounds for these three rules. -/
namespace Talmud.FishLocustsAndAMeatVow
open Catalog

def words : List String := ["הנודר", "מן", "הבשר", "מותר", "בבשר", "דגים", "וחגבים:"]

def context103bp16 : List String := ["מתני׳", "כל", "הבשר", "אסור", "לבשל", "בחלב", "חוץ", "מבשר", "דגים", "וחגבים", "ואסור", "להעלות", "עם", "הגבינה", "על", "השלחן", "חוץ", "מבשר", "דגים", "וחגבים"]
inductive Kind where
  | fish | locust | beef
  deriving DecidableEq
def included (k : Kind) := k == .beef
def restrictions (k : Kind) := (included k, included k, included k)

theorem textualCase  :
    ((words.drop 0).take 7 = ["הנודר", "מן", "הבשר", "מותר", "בבשר", "דגים", "וחגבים:"]) ∧
    (included .fish = false ∧ included .locust = false ∧ included .beef = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["מותר", "בבשר", "דגים", "וחגבים:"]) ∧
    (((context103bp16.drop 1).take 9 = ["כל", "הבשר", "אסור", "לבשל", "בחלב", "חוץ", "מבשר", "דגים", "וחגבים"] ∧ (context103bp16.drop 11).take 9 = ["להעלות", "עם", "הגבינה", "על", "השלחן", "חוץ", "מבשר", "דגים", "וחגבים"]) ∧ (∀ k : Kind, restrictions k = (false,false,false) ↔ k = .fish ∨ k = .locust)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  intro k
  cases k <;> decide

end Talmud.FishLocustsAndAMeatVow
