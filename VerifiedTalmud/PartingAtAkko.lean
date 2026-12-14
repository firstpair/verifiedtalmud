import VerifiedTalmud.Catalog
/-! 76b:3. The first flag records that the mishna treats Akko as overseas, the second that the report treats it as inside the Land of Israel. The first flag marks a step that leaves the Land, the second a permission to leave. Those escorting had no such permission, so they stopped at the border town. -/
namespace Talmud.PartingAtAkko
open Catalog

def words : List String := ["הרי", "זה", "גיטך", "אם", "לא", "באתי", "מכאן", "ועד", "שלשים", "יום", "כו':", "למימרא", "דעכו", "במדינת", "הים", "קיימא", "והא", "אמר", "רב", "ספרא", "כי", "הוו", "מיפטרי", "רבנן", "מהדדי", "בעכו", "הוו", "מפטרי", "משום", "דאסור", "לצאת", "מארץ", "לחוצה", "לארץ"]

abbrev conflict (mishnaOverseas reportInside : Bool) := mishnaOverseas && reportInside
abbrev mayGoFarther (leavesLand permitted : Bool) := !leavesLand || permitted

def inPassage (p : Person) : Bool :=
  if p = «rav-safra» then decide ((words.drop 17).take 3 = ["אמר", "רב", "ספרא"]) else
  false

theorem textualCase (m r : Bool) :
    (inPassage «rav-safra» = true ∧
     (words.drop 11).take 5 = ["למימרא", "דעכו", "במדינת", "הים", "קיימא"]) ∧
    (conflict m r = true ↔ (m = true ∧ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases r <;> decide

theorem consequence  :
    (inPassage «rav-safra» = true ∧
     (words.drop 25).take 9 = ["בעכו", "הוו", "מפטרי", "משום", "דאסור", "לצאת", "מארץ", "לחוצה", "לארץ"]) ∧
    (mayGoFarther true false = false ∧ mayGoFarther false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartingAtAkko
