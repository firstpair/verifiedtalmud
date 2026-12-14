import VerifiedTalmud.Catalog
/-! 75b:4. A true flag means the original is subject to a given restriction. The substitute follows it. The same answer covers the question about redemption and the one about sale by weight. -/
namespace Talmud.SubstituteSharesStatus
open Catalog

def words : List String := ["בכור", "אינו", "נפדה", "תמורתו", "מהו", "בכור", "אינו", "נשקל", "בליטרא", "תמורתו", "מהו", "אמר", "רבא", "תניא", "בכור", "ומעשר", "משהוממו", "עושין", "תמורה", "ותמורתן", "כיוצא", "בהן"]

abbrev substituteLimited (original : Bool) := original

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 11).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 8 = ["בכור", "ומעשר", "משהוממו", "עושין", "תמורה", "ותמורתן", "כיוצא", "בהן"]) ∧
    (substituteLimited o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["בכור", "אינו", "נפדה", "תמורתו", "מהו"]) ∧
    (substituteLimited a = substituteLimited b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.SubstituteSharesStatus
