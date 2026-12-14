import VerifiedTalmud.Catalog
/-! 24a:3. Associate each sage with the three words immediately describing his placement of the tefillin. The middle pronoun is shared but the two phrases differ. The same grammatical frame does not make the two practices identical. Compare the verbs and locations at the outer positions. -/
namespace Talmud.KapparaAndSheshaStorage
open Catalog

def words : List String := ["בר", "קפרא", "צייר", "להו", "בכילתא", "ומפיק", "למורשהון", "לבר", "רב", "שישא", "בריה", "דרב", "אידי", "מנח", "להו", "אשרשיפא", "ופריס", "סודרא", "עלוייהו"]

def method (p : Person) : List String := if p = «bar-kappara» then (words.drop 2).take 3 else if p = «rav-shesha-b-rav-idi» then (words.drop 13).take 3 else []

def inPassage (p : Person) : Bool :=
  if p = «bar-kappara» then decide ((words.drop 1).take 1 = ["קפרא"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 9).take 1 = ["שישא"]) else
  false

theorem textualCase  :
    (inPassage «bar-kappara» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 0).take 5 = ["בר", "קפרא", "צייר", "להו", "בכילתא"] ∧
     (words.drop 8).take 8 = ["רב", "שישא", "בריה", "דרב", "אידי", "מנח", "להו", "אשרשיפא"]) ∧
    (method «bar-kappara» ≠ method «rav-shesha-b-rav-idi» ∧ (method «bar-kappara»)[1]? = (method «rav-shesha-b-rav-idi»)[1]?) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «bar-kappara» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 5).take 3 = ["ומפיק", "למורשהון", "לבר"] ∧
     (words.drop 16).take 3 = ["ופריס", "סודרא", "עלוייהו"]) ∧
    ((method «bar-kappara»)[0]? ≠ (method «rav-shesha-b-rav-idi»)[0]? ∧ (method «bar-kappara»)[2]? ≠ (method «rav-shesha-b-rav-idi»)[2]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KapparaAndSheshaStorage
