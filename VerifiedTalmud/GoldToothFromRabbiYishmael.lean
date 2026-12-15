import VerifiedTalmud.Catalog
/-! 66b:1. The first flag marks that she was found beautiful as she was, the second that she was made beautiful. Her husband had vowed not to marry her unless she was beautiful; Rabbi Yishmael made her a gold tooth at his own expense, so the vow lapsed even though she had not been beautiful before. The flags are as before. The daughters of Israel were told to weep for Rabbi Yishmael who clothed them; without his remedy the vow stands only if she was not beautiful to begin with. -/
namespace Talmud.GoldToothFromRabbiYishmael
open Catalog

def words : List String := ["תנא", "שן", "תותבת", "היתה", "לה", "ועשה", "לה", "רבי", "ישמעאל", "שן", "של", "זהב", "משלו", "כי", "שכיב", "רבי", "ישמעאל", "פתח", "עליה", "ההוא", "ספדנא", "הכי", "בנות", "ישראל", "על", "ר'", "ישמעאל", "בכינה", "המלבישכן", "וכו'"]

abbrev vowLifted (foundBeautiful madeBeautiful : Bool) : Bool := foundBeautiful || madeBeautiful

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 8 = ["ועשה", "לה", "רבי", "ישמעאל", "שן", "של", "זהב", "משלו"]) ∧
    (vowLifted f true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 2 = ["בכינה", "המלבישכן"]) ∧
    (vowLifted false m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.GoldToothFromRabbiYishmael
