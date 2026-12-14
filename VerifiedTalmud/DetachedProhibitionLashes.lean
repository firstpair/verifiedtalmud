import VerifiedTalmud.Catalog
/-! 141a:17. The second flag marks the reason Rabbi Abba bar Mamal proposes for Rabbi Yehuda. The passage raises it as a question. Only a detached prohibition without the proposed reason escapes lashes. -/
namespace Talmud.DetachedProhibitionLashes
open Catalog

def words : List String := ["גמ׳", "בעי", "רבי", "אבא", "בר", "ממל", "טעמא", "דרבי", "יהודה", "משום", "דסבר", "לאו", "שניתק", "לעשה", "לוקין", "עליו"]

abbrev lashes (detached yehudaReason : Bool) := !detached || yehudaReason

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 3).take 3 = ["אבא", "בר", "ממל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 7).take 2 = ["דרבי", "יהודה"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 5 = ["לאו", "שניתק", "לעשה", "לוקין", "עליו"]) ∧
    (lashes true y = y) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (d y : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 3 = ["טעמא", "דרבי", "יהודה"]) ∧
    (lashes d y = false ↔ d = true ∧ y = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases y <;> decide

end Talmud.DetachedProhibitionLashes
