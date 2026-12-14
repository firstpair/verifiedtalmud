import VerifiedTalmud.Catalog
/-! 176a:3–4. One kind without witnesses, one without a date, one with a single witness: three, in each of which a child of a later marriage is still of unflawed lineage. The first flag marks witness signatures, the second delivery before witnesses; for the Tanna Rabbi Elazar delivery suffices even without signatures. Rabbi Elazar of the mishna is left unnamed, since the catalog does not settle which Tanna of that name is meant. -/
namespace Talmud.UnsignedBillHandedBeforeWitnesses
open Catalog

def paragraph3 : List String := ["מתיב", "רמי", "בר", "חמא", "שלשה", "גיטין", "פסולין", "ואם", "נישאת", "הולד", "כשר", "ואלו", "הן", "כתב", "בכתב", "ידו", "ואין", "עליו", "עדים", "יש", "עליו", "עדים", "ואין", "בו", "זמן", "יש", "בו", "זמן", "ואין", "בו", "אלא", "עד", "אחד", "הרי", "אלו", "שלשה", "גיטין", "פסולין", "ואם", "נישאת", "הולד", "כשר"]
def paragraph4 : List String := ["רבי", "אלעזר", "אומר", "אף", "על", "פי", "שאין", "עליו", "עדים", "אלא", "שנתנו", "לה", "בפני", "עדים", "כשר", "וגובה", "מנכסים", "משועבדים"]

def words : List String := paragraph3 ++ paragraph4
abbrev invalidBills (noWitnesses noDate oneWitness : Nat) : Nat := noWitnesses + noDate + oneWitness
abbrev validBill (signedByWitnesses handedBeforeWitnesses : Bool) := signedByWitnesses || handedBeforeWitnesses

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 0).take 4 = ["מתיב", "רמי", "בר", "חמא"]) else
  false

theorem textualCase  :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 33).take 5 = ["הרי", "אלו", "שלשה", "גיטין", "פסולין"]) ∧
    (invalidBills 1 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 45).take 12 = ["אף", "על", "פי", "שאין", "עליו", "עדים", "אלא", "שנתנו", "לה", "בפני", "עדים", "כשר"]) ∧
    (validBill false h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.UnsignedBillHandedBeforeWitnesses
