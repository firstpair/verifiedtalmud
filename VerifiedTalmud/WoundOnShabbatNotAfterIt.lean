import VerifiedTalmud.Catalog
/-! 4b:11–12. Neither on Shabbat evening nor at the conclusion of Shabbat; the flags mark those two times. The Friday-night reason is the wound inflicted on Shabbat, which does not apply once Shabbat has ended; Rabbi Zeira’s answer follows in the next paragraph, outside this range. -/
namespace Talmud.WoundOnShabbatNotAfterIt
open Catalog

def paragraph11 : List String := ["אמר", "מר", "בין", "כך", "ובין", "כך", "לא", "יבעול", "לא", "בערב", "שבת", "ולא", "במוצ\"ש", "בשלמא", "בערב", "שבת", "משום", "חבורה", "אלא", "במוצאי", "שבת", "אמאי", "לא"]
def paragraph12 : List String := ["אמר", "רבי", "זירא"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayConsummate (shabbatEve afterShabbat : Bool) : Bool := !shabbatEve && !afterShabbat
abbrev woundForbidden (onShabbat intercourse : Bool) : Bool := onShabbat && intercourse

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 24).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (e a : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 8).take 5 = ["לא", "בערב", "שבת", "ולא", "במוצ\"ש"]) ∧
    (mayConsummate e true = false ∧ mayConsummate true a = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases a <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 23).take 3 = ["אמר", "רבי", "זירא"]) ∧
    (woundForbidden true i = i ∧ woundForbidden false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.WoundOnShabbatNotAfterIt
