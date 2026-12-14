import VerifiedTalmud.Catalog
/-! 18a:9–11. Rava’s question. The first flag marks the view that calls hopping forewarned, the second full damage, which is always paid from the owner’s best property. The suggested reading: the view that hopping is not forewarned collects half damage from the body only, the view that it is forewarned from the best property. -/
namespace Talmud.PebbleHalfDamageFromBodyOrBest
open Catalog

def paragraph9 : List String := ["בעי", "רבא", "חצי", "נזק", "צרורות", "מגופו", "משלם", "או", "מעלייה", "משלם", "מגופו", "משלם", "דלא", "אשכחן", "חצי", "נזק", "דמשלם", "מעלייה", "או", "דלמא", "מעלייה", "משלם", "דלא", "אשכחן", "כאורחיה", "דמשלם", "מגופיה"]
def paragraph10 : List String := ["ת\"ש", "הידוס", "אינו", "מועד", "ויש", "אומרים", "הרי", "זה", "מועד", "הידוס", "סלקא", "דעתך", "אלא", "לאו", "הידוס", "והתיז"]
def paragraph11 : List String := ["ובהא", "קמיפלגי", "מאן", "דאמר", "אינו", "מועד", "קסבר", "מגופו", "משלם", "ומאן", "דאמר", "מועד", "קסבר", "מעלייה", "משלם"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev beyondTheBody (forewarnedView fullDamage : Bool) := forewarnedView || fullDamage

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["חצי", "נזק", "צרורות", "מגופו", "משלם", "או", "מעלייה", "משלם"]) ∧
    (beyondTheBody m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 52).take 6 = ["ומאן", "דאמר", "מועד", "קסבר", "מעלייה", "משלם"]) ∧
    (beyondTheBody s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PebbleHalfDamageFromBodyOrBest
