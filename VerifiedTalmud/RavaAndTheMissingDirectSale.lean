import VerifiedTalmud.Catalog
/-! 30b:1. The claimant asserts original ownership and denies selling directly to the possessor. This models the objection Rava accepts in the narrated exchange. A direct sale contradicts one of the premises regardless of the ownership flag. The test does not adjudicate other claims of title. -/
namespace Talmud.RavaAndTheMissingDirectSale
open Catalog

def words : List String := ["דהאי", "ארעא", "דידי", "היא", "ואת", "לא", "זבינתה", "מינאי", "זיל", "לאו", "בעל", "דברים", "דידי", "את", "אמר", "רבא", "דינא", "קאמר", "ליה:"]

abbrev objection (originalOwner directSale : Bool) := originalOwner && !directSale

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 14).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 8 = ["דהאי", "ארעא", "דידי", "היא", "ואת", "לא", "זבינתה", "מינאי"]) ∧
    (objection true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["לאו", "בעל", "דברים", "דידי", "את"] ∧
     (words.drop 16).take 3 = ["דינא", "קאמר", "ליה:"]) ∧
    (objection o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.RavaAndTheMissingDirectSale
