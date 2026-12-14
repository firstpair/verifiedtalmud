import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 15b:3–4. The flags mark material that was a vessel and material still usable as one. The mishna’s bed boards suggested support for his ruling that even worn vessels disqualify; the answer reads the mishna of boards still usable with their legs. Each piece keeps two legs: a long side with two, or a short side with two. Together the two pieces would carry four. -/
namespace Talmud.WornVesselsAsSukkaRoofing
open Catalog

def paragraph3 : List String := ["או", "בארוכות", "המטה:", "לימא", "מסייע", "ליה", "לר'", "אמי", "בר", "טביומי", "דאמר", "רבי", "אמי", "בר", "טביומי", "סככה", "בבלאי", "כלים", "פסולה"]
def paragraph4 : List String := ["כדאמר", "ר'", "חנן", "אמר", "רבי", "בארוכה", "ושתי", "כרעים", "בקצרה", "ושתי", "כרעים", "ה\"נ", "בארוכה", "ושתי", "כרעים", "בקצרה", "ושתי", "כרעי'"]

def words : List String := paragraph3 ++ paragraph4
abbrev fitRoofing (fromVessel stillUsable : Bool) : Bool := !fromVessel || !stillUsable
abbrev legs (longSide shortSide : Nat) : Nat := longSide + shortSide

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ami-b-tavyomei» then decide ((words.drop 12).take 4 = ["אמי", "בר", "טביומי", "סככה"]) else
  if p = «rebbi-hanan» then decide ((words.drop 21).take 3 = ["חנן", "אמר", "רבי"]) else
  if p = «rabi» then decide ((words.drop 22).take 3 = ["אמר", "רבי", "בארוכה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-ami-b-tavyomei» = true ∧
     inPassage «rebbi-hanan» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 15).take 4 = ["סככה", "בבלאי", "כלים", "פסולה"]) ∧
    (fitRoofing true u = true ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (l s : Nat) :
    (inPassage «rabbi-ami-b-tavyomei» = true ∧
     inPassage «rebbi-hanan» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 24).take 6 = ["בארוכה", "ושתי", "כרעים", "בקצרה", "ושתי", "כרעים"]) ∧
    (l = 2 → s = 2 → legs l s = 4) := by
  refine ⟨by decide, ?_⟩
  unfold legs
  omega

end Talmud.WornVesselsAsSukkaRoofing
