import VerifiedTalmud.Catalog
/-! 2b:20. The first flag marks the view of Rabbi Yehoshua ben Korḥa, the second that the doubled phrase in question is “city and city”. On the first view both doubled phrases distinguish Shushan from other cities. The flags are as before. For Rabbi Yehoshua ben Korḥa “province and province” already distinguishes Shushan, so “city and city” cannot serve that purpose and the Gemara asks what it teaches. -/
namespace Talmud.CityAndCityForRabbiYehoshuaBenKorha
open Catalog

def words : List String := ["עיר", "ועיר", "נמי", "לחלק", "בין", "שושן", "לשאר", "עיירות", "אלא", "לרבי", "יהושע", "בן", "קרחה", "בשלמא", "מדינה", "ומדינה", "לחלק", "בין", "שושן", "לשאר", "עיירות", "אלא", "עיר", "ועיר", "למאי", "אתא"]

abbrev cityForShushan (korhaView cityPhrase : Bool) : Bool := if korhaView then !cityPhrase else true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-korha» then decide ((words.drop 10).take 3 = ["יהושע", "בן", "קרחה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 0).take 8 = ["עיר", "ועיר", "נמי", "לחלק", "בין", "שושן", "לשאר", "עיירות"]) ∧
    (cityForShushan false c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yehoshua-b-korha» = true ∧
     (words.drop 21).take 5 = ["אלא", "עיר", "ועיר", "למאי", "אתא"]) ∧
    (cityForShushan true c = !c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CityAndCityForRabbiYehoshuaBenKorha
