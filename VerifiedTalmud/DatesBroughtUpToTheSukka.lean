import VerifiedTalmud.Catalog
/-! 26b:8–9. The first flag marks food eaten beyond tasting, the second stringency beyond the law. Rabban Yoḥanan ben Zakkai was given a dish to taste and Rabban Gamliel two dates and a bucket of water, and they said: bring them up to the sukka. Rabban Gamliel appears as ר"ג and is not linked. The first flag marks food less than an egg-bulk, the second bread. Less than an egg-bulk does not require the sukka, so Rabbi Tzadok ate it outside. Rabbi Tzadok is left unnamed: the catalog’s two entries for him cannot yet be told apart. -/
namespace Talmud.DatesBroughtUpToTheSukka
open Catalog

def paragraph8 : List String := ["מתני׳", "מעשה", "והביאו", "לו", "לרבן", "יוחנן", "בן", "זכאי", "לטעום", "את", "התבשיל", "ולר\"ג", "שני", "כותבות", "ודלי", "של", "מים", "ואמרו", "העלום", "לסוכה"]
def paragraph9 : List String := ["וכשנתנו", "לו", "לר'", "צדוק", "אוכל", "פחות", "מכביצה", "נטלו", "במפה", "ואכלו", "חוץ", "לסוכה", "ולא", "בירך", "אחריו:"]

def words : List String := paragraph8 ++ paragraph9
abbrev eatInSukka (beyondTasting stringent : Bool) := beyondTasting || stringent
abbrev sukkaRequired (lessThanEgg bread : Bool) := bread && !lessThanEgg

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 4).take 4 = ["לרבן", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 17).take 3 = ["ואמרו", "העלום", "לסוכה"]) ∧
    (eatInSukka false true = true ∧ eatInSukka true s = true ∧ eatInSukka false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 24).take 3 = ["אוכל", "פחות", "מכביצה"]) ∧
    (sukkaRequired true true = false ∧ sukkaRequired false true = true ∧ sukkaRequired l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.DatesBroughtUpToTheSukka
