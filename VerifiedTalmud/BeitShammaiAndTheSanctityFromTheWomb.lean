import VerifiedTalmud.Catalog
/-! 33a:17. It asks why Rav Ḥisda does not establish the whole baraita according to Beit Shammai; the answer limits Beit Shammai to the firstborn. The first flag says the animal is a firstborn, whose sanctity is from the womb; the second that it is blemished. Beit Shammai may keep its sanctity for a firstborn only, not for a disqualified consecrated animal. -/
namespace Talmud.BeitShammaiAndTheSanctityFromTheWomb
open Catalog

def words : List String := ["ורב", "חסדא", "לוקמה", "כולה", "כב\"ש", "דלמא", "עד", "כאן", "לא", "קאמרי", "ב\"ש", "אלא", "בבכור", "דקדושתו", "מרחם", "אבל", "פסולי", "המוקדשין", "דאין", "קדושתו", "מרחם", "לא"]

abbrev bsRetains (firstborn blemished : Bool) : Bool := firstborn
abbrev proposedFor : Person := «rav-chisda»

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["ורב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 4 = ["ורב", "חסדא", "לוקמה", "כולה"]) ∧
    (proposedFor = «rav-chisda» ∧ bsRetains true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 13).take 9 = ["דקדושתו", "מרחם", "אבל", "פסולי", "המוקדשין", "דאין", "קדושתו", "מרחם", "לא"]) ∧
    (bsRetains f b = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases b <;> decide

end Talmud.BeitShammaiAndTheSanctityFromTheWomb
