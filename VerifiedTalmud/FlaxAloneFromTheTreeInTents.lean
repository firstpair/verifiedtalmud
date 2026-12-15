import VerifiedTalmud.Catalog
/-! 27b:9. The first flag marks a substance that comes from a tree, the second flax. Of what comes from a tree, only flax. The flags are as before. He derives it by a verbal analogy between “tent” in the laws of impurity and “tent” of the Tabernacle; substances not from a tree are unaffected by the restriction. -/
namespace Talmud.FlaxAloneFromTheTreeInTents
open Catalog

def words : List String := ["והיוצא", "מן", "העץ", "אינו", "מטמא", "טומאת", "אהלים", "אלא", "פשתן:", "מנלן", "אמר", "רבי", "אלעזר", "גמר", "אהל", "אהל"]

abbrev tentImpure (fromTree flax : Bool) : Bool := !fromTree || flax

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 10).take 3 = ["אמר", "רבי", "אלעזר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 5 = ["אינו", "מטמא", "טומאת", "אהלים", "אלא"]) ∧
    (tentImpure true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 13).take 3 = ["גמר", "אהל", "אהל"]) ∧
    (tentImpure false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.FlaxAloneFromTheTreeInTents
