import VerifiedTalmud.Catalog
/-! 27b:18. Follow the aligned key and the questions at 27b:19, 23, 24 and 28a:6. Lamed cues Elazar ben Shamua. The final nun after the quotation mark cues Neḥunya ben HaKana. The first three questions begin on this page. The fourth follows the continuation of Perida’s account on 28a. -/
namespace Talmud.FourCuesForLongevity
open Catalog

def words : List String := ["זלפ\"ן", "סימן:"]

abbrev letters1323 := (words.headD "").toList
abbrev sequence1323 : List Person := [«rabbi-zakkai», «rabbi-elazar-b-shamua», «rabbi-perida», «rabbi-nehunya-b-hakanah»]
def inPassage (p : Person) : Bool :=
  if p = «rabbi-zakkai» then decide (letters1323[0]? = some 'ז') else
  if p = «rabbi-elazar-b-shamua» then decide (letters1323[1]? = some 'ל') else
  if p = «rabbi-perida» then decide (letters1323[2]? = some 'פ') else
  if p = «rabbi-nehunya-b-hakanah» then decide (letters1323[4]? = some 'ן') else
  false

theorem textualCase  :
    (inPassage «rabbi-zakkai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-perida» = true ∧
     inPassage «rabbi-nehunya-b-hakanah» = true ∧
     (words.drop 0).take 2 = ["זלפ\"ן", "סימן:"]) ∧
    (sequence1323.Nodup ∧ sequence1323.length = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-zakkai» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     inPassage «rabbi-perida» = true ∧
     inPassage «rabbi-nehunya-b-hakanah» = true ∧
     (words.drop 0).take 1 = ["זלפ\"ן"]) ∧
    (sequence1323.take 3 = [«rabbi-zakkai», «rabbi-elazar-b-shamua», «rabbi-perida»] ∧ sequence1323.drop 3 = [«rabbi-nehunya-b-hakanah»]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourCuesForLongevity
