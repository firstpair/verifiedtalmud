import VerifiedTalmud.Catalog
/-! 24a:2–3. The first flag marks what is left for the man himself, the second a farmer’s pair of oxen, the third Rabbi Eliezer’s view. “He” is sustained from the valuation, not his wife and children. The flags are as above. Rabbi Eliezer of the mishna (ben Hyrcanus) leaves a farmer his oxen; the Rabbis hold they are property, not tools of his trade. -/
namespace Talmud.OxenForTheFarmer
open Catalog

def paragraph2 : List String := ["אבל", "לא", "לאשתו", "ובניו", "וכו':", "מ\"ט", "הוא", "מערכך", "ולא", "אשתו", "ובניו", "מערכך:"]
def paragraph3 : List String := ["רבי", "אליעזר", "אומר", "אם", "היה", "איכר", "נותן", "לו", "צמדו", "[וכו']:", "ורבנן", "הנהו", "לאו", "כלי", "אומנות", "נינהו", "אלא", "נכסים", "נינהו:"]

def words : List String := paragraph2 ++ paragraph3
abbrev keeps (forHimself isOxen followsEliezer : Bool) : Bool := forHimself && (!isOxen || followsEliezer)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 12).take 3 = ["רבי", "אליעזר", "אומר"]) else
  false

theorem textualCase (o e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 6).take 6 = ["הוא", "מערכך", "ולא", "אשתו", "ובניו", "מערכך:"]) ∧
    (keeps false o e = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 22).take 9 = ["ורבנן", "הנהו", "לאו", "כלי", "אומנות", "נינהו", "אלא", "נכסים", "נינהו:"]) ∧
    (keeps true true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.OxenForTheFarmer
