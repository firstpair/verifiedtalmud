import VerifiedTalmud.Catalog
/-! 16a:17. The flags mark that the act is commanded by a verse and that it is repeated beyond the verse. A blast commanded by the verse (“Sound a shofar”) needs no reason; only a repetition does. Why the tekia and terua are sounded while the congregation sits and again while it stands. The flags mark the sitting and the standing series; the custom has both. -/
namespace Talmud.WhyBlastWhileSitting
open Catalog

def words : List String := ["(ואמר)", "רבי", "יצחק", "למה", "תוקעין", "בר\"ה", "למה", "תוקעין", "רחמנא", "אמר", "תקעו", "אלא", "למה", "מריעין", "מריעין", "רחמנא", "אמר", "זכרון", "תרועה", "אלא", "למה", "תוקעין", "ומריעין", "כשהן", "יושבין"]

abbrev blowsTwice (sitting standing : Bool) : Bool := sitting && standing
abbrev needsReason (commanded repeated : Bool) : Bool := !commanded || repeated
abbrev asker : Person := «rabbi-yitzhak»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 2 = ["רבי", "יצחק"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 8).take 3 = ["רחמנא", "אמר", "תקעו"]) ∧
    (needsReason true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 20).take 5 = ["למה", "תוקעין", "ומריעין", "כשהן", "יושבין"]) ∧
    (asker = «rabbi-yitzhak» ∧ blowsTwice true true = true ∧ blowsTwice true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyBlastWhileSitting
