import VerifiedTalmud.Catalog
/-! 65a:17. The first flag marks such conduct, the second Rav Huna’s view. On his view they are unfit to marry a priest. The first flag marks the strict father, the second daughters lying together. He did not let them lie next to one another; the Gemara suggests this supports Rav Huna. -/
namespace Talmud.WomenRubbingAndTheSeparatedDaughters
open Catalog

def words : List String := ["לא", "שביק", "להו", "גניאן", "גבי", "הדדי", "לימא", "מסייע", "ליה", "לרב", "הונא", "דאמר", "ר\"ה", "נשים", "המסוללות", "זו", "בזו"]

abbrev unfitForPriest (rubbing hunaView : Bool) : Bool := rubbing && hunaView
abbrev allowedTogether (fatherStrict sisters : Bool) : Bool := !(fatherStrict && sisters)

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 9).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 13).take 4 = ["נשים", "המסוללות", "זו", "בזו"]) ∧
    (unfitForPriest r true = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 6 = ["לא", "שביק", "להו", "גניאן", "גבי", "הדדי"]) ∧
    (allowedTogether true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WomenRubbingAndTheSeparatedDaughters
