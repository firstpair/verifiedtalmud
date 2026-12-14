import VerifiedTalmud.Catalog
/-! 40a:7. The first flag says the next day is a Festival, the second that one bathes fully. After Shabbat one bathes at once. On the Festival he may enter, sweat and rinse off in the outer room, but not bathe fully. -/
namespace Talmud.BathhouseSealedBeforeTheFestival
open Catalog

def words : List String := ["ת\"ר", "מרחץ", "שפקקו", "נקביו", "מע\"ש", "למוצ\"ש", "רוחץ", "בו", "מיד", "פקקו", "נקביו", "מעי\"ט", "למחר", "נכנס", "ומזיע", "ויוצא", "ומשתטף", "בבית", "החיצון"]

abbrev bathingAllowed (festival fullBathing : Bool) := !festival || !fullBathing

theorem textualCase (f : Bool) :
    ((words.drop 1).take 8 = ["מרחץ", "שפקקו", "נקביו", "מע\"ש", "למוצ\"ש", "רוחץ", "בו", "מיד"]) ∧
    (bathingAllowed false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 13).take 6 = ["נכנס", "ומזיע", "ויוצא", "ומשתטף", "בבית", "החיצון"]) ∧
    (bathingAllowed true f = !f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.BathhouseSealedBeforeTheFestival
