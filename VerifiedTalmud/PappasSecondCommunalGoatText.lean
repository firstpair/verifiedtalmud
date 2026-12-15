import VerifiedTalmud.Catalog
/-! 41a:11. Follow Rav Pappa’s hypothetical limit to what is explicit in the communal bull passage. The reply continues at 41b paragraph 1 with the diaphragm and two kidneys. Treat the kidneys as one listed category. -/
namespace Talmud.PappasSecondCommunalGoatText
open Catalog

def words : List String := ["אמר", "מר", "חטאתם", "אלו", "שעירי", "עבודת", "כוכבים", "תיפוק", "ליה", "מקרא", "קמא", "דאמר", "מר", "החטאת", "לרבות", "שעירי", "עבודת", "כוכבים", "אמר", "רב", "פפא", "איצטריך", "סלקא", "דעתך", "אמינא", "הני", "מילי", "הזאות", "דכתיבן", "בגופיה"]

inductive Detail where | sprinklings | diaphragm | kidneys deriving DecidableEq
open Detail
abbrev transferred (extra : Bool) (d : Detail) := d = sprinklings ∨ extra = true

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 19).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 18).take 4 = ["אמר", "רב", "פפא", "איצטריך"] ∧
     (words.drop 25).take 5 = ["הני", "מילי", "הזאות", "דכתיבן", "בגופיה"]) ∧
    (transferred false sprinklings ∧ ¬ transferred false diaphragm ∧ ¬ transferred false kidneys) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Detail) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 2).take 5 = ["חטאתם", "אלו", "שעירי", "עבודת", "כוכבים"] ∧
     (words.drop 7).take 4 = ["תיפוק", "ליה", "מקרא", "קמא"]) ∧
    ((transferred true d ∧ ¬ transferred false d) ↔ d = diaphragm ∨ d = kidneys) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PappasSecondCommunalGoatText
