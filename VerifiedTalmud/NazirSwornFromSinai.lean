import VerifiedTalmud.Catalog
/-! 4a:1–2. The flags mark being a nazirite and kiddush wine required only by rabbinic law. His Torah obligation from Sinai overrides it. The flags mark the oath to drink and the later nazirite vow. Naziriteship takes effect on the oath and forbids the wine. -/
namespace Talmud.NazirSwornFromSinai
open Catalog

def paragraph1 : List String := ["הרי", "מושבע", "ועומד", "עליו", "מהר", "סיני"]
def paragraph2 : List String := ["אלא", "כי", "הא", "דאמר", "רבא", "שבועה", "שאשתה", "וחזר", "ואמר", "הריני", "נזיר", "אתיא", "נזירות", "חיילא", "על", "שבועה"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayDrinkKiddush (nazirite kiddushRabbinic : Bool) := !nazirite || !kiddushRabbinic
abbrev mayDrink (oathToDrink naziriteAfter : Bool) := oathToDrink && !naziriteAfter

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["הרי", "מושבע", "ועומד", "עליו", "מהר", "סיני"]) ∧
    (mayDrinkKiddush true true = false ∧ mayDrinkKiddush false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 18).take 4 = ["נזירות", "חיילא", "על", "שבועה"]) ∧
    (mayDrink true true = false ∧ mayDrink true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NazirSwornFromSinai
