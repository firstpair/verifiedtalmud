import VerifiedTalmud.Catalog
/-! 91a:2–3. The first flag marks a necessity such as wine, oil or fine flour, the second the Land of Israel. Profiting from necessities there is forbidden; other goods are not restricted. The first flag marks that oil was plentiful in his locale, the second that the good is a necessity. Where oil is plentiful, trading in it does not harm the poor, so it is permitted; a scarce necessity stays forbidden. -/
namespace Talmud.ProfitOnWineAndOil
open Catalog

def paragraph2 : List String := ["ת\"ר", "אין", "משתכרים", "בארץ", "ישראל", "בדברים", "שיש", "בהן", "חיי", "נפש", "כגון", "יינות", "שמנים", "וסלתות"]
def paragraph3 : List String := ["אמרו", "עליו", "על", "ר'", "אלעזר", "בן", "עזריה", "שהיה", "משתכר", "ביין", "ושמן", "ביין", "סבר", "לה", "כר\"י", "בשמן", "באתריה", "דר'", "אלעזר", "בן", "עזריה", "שכיח", "מישחא"]

def words : List String := paragraph2 ++ paragraph3
abbrev mayProfit (necessity inIsrael : Bool) : Bool := !(necessity && inIsrael)
abbrev oilTradeOk (plentiful necessity : Bool) : Bool := plentiful || !necessity

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 18).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 1).take 9 = ["אין", "משתכרים", "בארץ", "ישראל", "בדברים", "שיש", "בהן", "חיי", "נפש"]) ∧
    (mayProfit true true = false ∧ mayProfit false i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 35).take 2 = ["שכיח", "מישחא"]) ∧
    (oilTradeOk true n = true ∧ oilTradeOk false true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ProfitOnWineAndOil
