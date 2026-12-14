import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 53a:13. A large stain, of three split beans, raises concern that she is a zava; a small one does not. Rabbi Yehuda ben Agra said it in the name of Rabbi Yosei, not the other way. -/
namespace Talmud.ConcernForALargeStain
open Catalog

def words : List String := ["ורמינהו", "הרואה", "כתם", "לראיה", "מרובה", "חוששת", "לראיה", "מועטת", "אינה", "חוששת", "זו", "דברי", "רבי", "יהודה", "בן", "אגרא", "שאמר", "משום", "רבי", "יוסי"]

abbrev concern (splitBeans : Nat) : Bool := decide (3 ≤ splitBeans)
abbrev transmits (teller source : Person) : Bool := teller == «rabbi-yehudah-b-agra» && source == «rabbi-yose-b-chalafta»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-agra» then decide ((words.drop 12).take 4 = ["רבי", "יהודה", "בן", "אגרא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 4 = ["שאמר", "משום", "רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-agra» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 3).take 3 = ["לראיה", "מרובה", "חוששת"]) ∧
    (concern 3 = true ∧ concern 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-agra» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 6 = ["זו", "דברי", "רבי", "יהודה", "בן", "אגרא"]) ∧
    (transmits «rabbi-yehudah-b-agra» «rabbi-yose-b-chalafta» = true ∧ transmits «rabbi-yose-b-chalafta» «rabbi-yehudah-b-agra» = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConcernForALargeStain
