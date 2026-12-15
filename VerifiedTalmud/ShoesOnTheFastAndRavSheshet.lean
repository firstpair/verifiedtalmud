import VerifiedTalmud.Catalog
/-! 12b:3. The first flag marks Sages seen wearing shoes on a communal fast, the second the possibility that they also ate. The Sages offered the shoes as proof that the prohibition is lenient. Rav Sheshet, angry, said they may have eaten too: what lax people do proves nothing. -/
namespace Talmud.ShoesOnTheFastAndRavSheshet
open Catalog

def words : List String := ["אמרו", "ליה", "רבנן", "לרב", "ששת", "הא", "קא", "חזינן", "רבנן", "דמסיימי", "מסנייהו", "ואתו", "לבי", "תעניתא", "איקפד", "ואמר", "להו", "דלמא", "מיכל", "נמי", "אכול"]

abbrev provesLeniency (woreShoes mayHaveEaten : Bool) : Bool := woreShoes && !mayHaveEaten

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 3).take 2 = ["לרב", "ששת"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 9).take 5 = ["דמסיימי", "מסנייהו", "ואתו", "לבי", "תעניתא"]) ∧
    (provesLeniency true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 14).take 7 = ["איקפד", "ואמר", "להו", "דלמא", "מיכל", "נמי", "אכול"]) ∧
    (provesLeniency true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShoesOnTheFastAndRavSheshet
