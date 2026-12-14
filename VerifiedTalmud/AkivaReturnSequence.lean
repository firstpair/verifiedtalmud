import VerifiedTalmud.Catalog
/-! 13a:14. List the three visits in the reconstruction, including the return to Rabbi Akiva. The same teacher stands at both ends and a different one in the middle. Reversal preserves the names, not the content learned. -/
namespace Talmud.AkivaReturnSequence
open Catalog

def words : List String := ["בשלמא", "שימוש", "אשימוש", "לא", "קשיא", "מעיקרא", "אתא", "לקמיה", "דר\"ע", "ומדלא", "מצי", "למיקם", "אליביה", "אתא", "לקמיה", "דרבי", "ישמעאל", "וגמר", "גמרא", "והדר", "אתא", "לקמיה", "דר\"ע", "וסבר", "סברא"]

abbrev visits := [«rabbi-akiva»,«rabbi-yishmael-b-elisha»,«rabbi-akiva»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 8).take 1 = ["דר\"ע"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 16).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 6 = ["אתא", "לקמיה", "דרבי", "ישמעאל", "וגמר", "גמרא"] ∧
     (words.drop 19).take 6 = ["והדר", "אתא", "לקמיה", "דר\"ע", "וסבר", "סברא"]) ∧
    (visits.count «rabbi-akiva» = 2 ∧ visits.count «rabbi-yishmael-b-elisha» = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 4 = ["מעיקרא", "אתא", "לקמיה", "דר\"ע"]) ∧
    (visits.reverse = visits ∧ visits[0]? ≠ visits[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaReturnSequence
