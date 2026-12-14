import VerifiedTalmud.Catalog
/-! 97b:12–13. The first flag marks that she sold part; the second the principle that part of the money is like all of it, which the Gemara first ascribes to the Rabbis and denies to Rabbi Shimon. Rabbi Meir excludes her because her virginity is not complete; Rabbi Elazar and Rabbi Shimon permit her, treating part as like the whole, the opposite of what the Gemara first assumed. -/
namespace Talmud.PartOfTheMoneyLikeAllOfIt
open Catalog

def paragraph12 : List String := ["למימרא", "דרבי", "שמעון", "סבר", "דלא", "אמרי'", "מקצת", "כסף", "ככל", "כסף", "ורבנן", "סברי", "אמרי'", "מקצת", "כסף", "ככל", "כסף"]
def paragraph13 : List String := ["הא", "איפכא", "שמעינן", "להו", "דתניא", "(ויקרא", "כא,", "יג)", "והוא", "אשה", "בבתוליה", "פרט", "לבוגרת", "שכלו", "בתוליה", "דברי", "ר\"מ", "ר'", "אלעזר", "ור'", "שמעון", "מכשירין", "בבוגרת"]

def words : List String := paragraph12 ++ paragraph13
abbrev needsCourt (soldPart partLikeWhole : Bool) := soldPart && !partLikeWhole
abbrev fitForHighPriest (grownWoman partLikeWhole : Bool) := !grownWoman || partLikeWhole

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 1).take 2 = ["דרבי", "שמעון"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 4 = ["מקצת", "כסף", "ככל", "כסף"]) ∧
    (needsCourt true false = true ∧ needsCourt true true = false ∧ needsCourt false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 28).take 4 = ["פרט", "לבוגרת", "שכלו", "בתוליה"] ∧
     (words.drop 38).take 2 = ["מכשירין", "בבוגרת"]) ∧
    (fitForHighPriest true false = false ∧ fitForHighPriest true true = true ∧ fitForHighPriest false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PartOfTheMoneyLikeAllOfIt
