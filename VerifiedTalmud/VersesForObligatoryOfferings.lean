import VerifiedTalmud.Catalog
/-! 14b:11–12. The first flag marks a vow or gift offering, the second an obligatory one. Vows and gifts are already mentioned, so it speaks of the burnt offerings of a woman after childbirth and of a leper. The first flag marks a vow meal offering, the second a gift. Both are already stated, so it speaks of the meal offering of a sota, the offering of jealousy. -/
namespace Talmud.VersesForObligatoryOfferings
open Catalog

def paragraph11 : List String := ["ולעולותיכם", "במה", "הכתוב", "מדבר", "אי", "בעולת", "נדר", "הרי", "כבר", "אמור", "נדריכם", "ואי", "בעולת", "נדבה", "הרי", "כבר", "אמור", "ונדבותיכם", "הא", "אינו", "מדבר", "אלא", "בעולת", "יולדת", "ועולת", "מצורע"]
def paragraph12 : List String := ["ולמנחותיכם", "במה", "הכתוב", "מדבר", "אי", "במנחת", "נדר", "הרי", "כבר", "אמור", "אי", "במנחת", "נדבה", "הרי", "כבר", "אמור", "הא", "אינו", "מדבר", "אלא", "במנחת", "סוטה", "ובמנחת", "קנאות"]

def words : List String := paragraph11 ++ paragraph12
abbrev burntVerse (vowOrGift obligatory : Bool) : Bool := !vowOrGift && obligatory
abbrev mealVerse (vow gift : Bool) : Bool := !vow && !gift

theorem textualCase (o : Bool) :
    ((words.drop 18).take 8 = ["הא", "אינו", "מדבר", "אלא", "בעולת", "יולדת", "ועולת", "מצורע"]) ∧
    (burntVerse false o = o ∧ burntVerse true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (v : Bool) :
    ((words.drop 45).take 5 = ["אלא", "במנחת", "סוטה", "ובמנחת", "קנאות"]) ∧
    (mealVerse false false = true ∧ mealVerse v true = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.VersesForObligatoryOfferings
