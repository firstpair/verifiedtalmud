import VerifiedTalmud.Catalog
/-! 27a:25. The flags mark visitors and a charity collected for their town. They ask to take back their charity for the poor of their own town. Rav Ḥana bar Ḥanilai is the catalog’s rabbi-chana-b-chanilai (Hebrew רבי חנא). Rav Ḥana bar Ḥanilai with all the people of his town; ר"ה is read as Rav Huna, as the English has it. -/
namespace Talmud.RavHunasFastAndTheCharity
open Catalog

def words : List String := ["ר\"ה", "גזר", "תעניתא", "על", "לגביה", "רב", "חנה", "בר", "חנילאי", "וכל", "בני", "מתיה", "רמו", "עלייהו", "צדקה", "ויהבו", "כי", "בעו", "למיתי", "אמרו", "ליה", "נותבה", "לן", "מר", "וניזול", "ונפרנס", "בה", "עניי", "מאתין"]

abbrev keepsForTown (sameTown separateCharity : Bool) : Bool := !sameTown && separateCharity
abbrev visitor : Person := «rabbi-chana-b-chanilai»

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 1 = ["ר\"ה"]) else
  if p = «rabbi-chana-b-chanilai» then decide ((words.drop 5).take 4 = ["רב", "חנה", "בר", "חנילאי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-chana-b-chanilai» = true ∧
     (words.drop 21).take 8 = ["נותבה", "לן", "מר", "וניזול", "ונפרנס", "בה", "עניי", "מאתין"]) ∧
    (keepsForTown false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-chana-b-chanilai» = true ∧
     (words.drop 0).take 9 = ["ר\"ה", "גזר", "תעניתא", "על", "לגביה", "רב", "חנה", "בר", "חנילאי"]) ∧
    (visitor = «rabbi-chana-b-chanilai» ∧ keepsForTown true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavHunasFastAndTheCharity
