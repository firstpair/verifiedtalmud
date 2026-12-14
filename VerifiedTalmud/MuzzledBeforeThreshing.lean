import VerifiedTalmud.Catalog
/-! 90b:9–11. The flags mark a muzzle put on before threshing and its staying on while the animal threshes. He asked whether “in its threshing” excludes it. Rabbi Yonatan here is the early Amora, a priest, who asked Rabbi Simai. The flags mark a muzzle and threshing. As a priest may not be drunk when he enters wherever he drank, so there may be no muzzle at the time of threshing wherever it was put on. -/
namespace Talmud.MuzzledBeforeThreshing
open Catalog

def paragraph9 : List String := ["בעא", "מיניה", "רבי", "יונתן", "מרבי", "סימאי", "חסמה", "מבחוץ", "מהו", "שור", "בדישו", "אמר", "רחמנא", "והא", "לאו", "בדישו", "הוא", "או", "דלמא", "לא", "תדוש", "בחסימה", "אמר", "רחמנא"]
def paragraph10 : List String := ["א\"ל", "מבית", "אביך", "אתה", "למד", "(ויקרא", "י,", "ט)", "יין", "ושכר", "אל", "תשת", "אתה", "ובניך", "אתך", "בבואכם", "בבואכם", "הוא", "דאסור", "הא", "מישתא", "ומיעל", "שרי"]
def paragraph11 : List String := ["(ויקרא", "י,", "י)", "ולהבדיל", "בין", "הקדש", "ובין", "החול", "אמר", "רחמנא", "אלא", "מה", "התם", "בשעת", "ביאה", "לא", "תהא", "שכרות", "הכא", "נמי", "בשעת", "דישה", "לא", "תהא", "חסימה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev atThreshing (muzzledOutside stillMuzzled : Bool) := stillMuzzled || !muzzledOutside
abbrev violation (muzzled threshing : Bool) := muzzled && threshing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 2).take 2 = ["רבי", "יונתן"]) else
  if p = «rebbi-simai» then decide ((words.drop 4).take 2 = ["מרבי", "סימאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 6).take 3 = ["חסמה", "מבחוץ", "מהו"]) ∧
    (atThreshing true true = true ∧ atThreshing true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rebbi-simai» = true ∧
     (words.drop 67).take 5 = ["בשעת", "דישה", "לא", "תהא", "חסימה"]) ∧
    (violation true true = true ∧ violation m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.MuzzledBeforeThreshing
