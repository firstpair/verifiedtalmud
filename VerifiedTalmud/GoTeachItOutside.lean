import VerifiedTalmud.Catalog
/-! 9a:6. First flag: the spot is between the side posts; second: it is under the cross beam. That area was said to have the status of a karmelit. First flag: the baraita is accepted law; second: Rabbi Yoḥanan rejects it. He told Rabbi Zakkai to teach it outside, so it is not taught in the hall. Rabbi Zakkai is left unnamed: the catalog’s rabbi-zakkai is the Tanna, and this is Rabbi Yoḥanan’s disciple. -/
namespace Talmud.GoTeachItOutside
open Catalog

def words : List String := ["תני", "ר'", "זכאי", "קמיה", "דר'", "יוחנן", "בין", "לחיים", "ותחת", "הקורה", "נידון", "ככרמלית", "אמר", "ליה", "פוק", "תני", "לברא"]

abbrev karmelit (betweenPosts underBeam : Bool) : Bool := betweenPosts && underBeam
abbrev taughtInside (accepted : Bool) (yochananRejects : Bool) : Bool := accepted && !yochananRejects

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 1 = ["יוחנן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 6 = ["בין", "לחיים", "ותחת", "הקורה", "נידון", "ככרמלית"]) ∧
    (karmelit true true = true ∧ karmelit b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["אמר", "ליה", "פוק", "תני", "לברא"]) ∧
    (taughtInside true true = false ∧ taughtInside a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.GoTeachItOutside
