import VerifiedTalmud.Catalog
/-! 9a:5. The flags mark that the owner has a trusted treasurer and that the person is the owner of the money. Rabbi Elazar (ben Pedat, the Amora) says the owner should still tie up and count his money. Same flags. The Temple officials tied up and counted though fully trusted, so the owner counts whether or not he has a treasurer. -/
namespace Talmud.TieAndCountEvenWithATreasurer
open Catalog

def words : List String := ["א\"ר", "אלעזר", "אע\"פ", "שיש", "לו", "לאדם", "גזבר", "נאמן", "בתוך", "ביתו", "יצור", "וימנה", "שנאמר", "(מלכים", "ב", "יב,", "יא)", "ויצורו", "וימנו"]

abbrev shouldTieAndCount (hasTreasurer isOwner : Bool) : Bool := isOwner

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["אלעזר"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 6).take 6 = ["גזבר", "נאמן", "בתוך", "ביתו", "יצור", "וימנה"]) ∧
    (shouldTieAndCount true o = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 2 = ["ויצורו", "וימנו"]) ∧
    (shouldTieAndCount h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TieAndCountEvenWithATreasurer
