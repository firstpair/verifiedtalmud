import VerifiedTalmud.Catalog
/-! 59b:14–15. The flags mark the synagogue and a Shabbat or Festival, when many people come and might suspect his lineage. On Mondays and Thursdays he may yield. The flags mark Shabbat and the priests deferring to him as their superior. Even Rabbi Ami and Rabbi Asi, the leading priests of Eretz Yisrael, deferred to Rav Huna. -/
namespace Talmud.PriestDefersOnWeekdays
open Catalog

def paragraph14 : List String := ["אמר", "רב", "מתנה", "הא", "דאמרת", "בבהכ\"נ", "לא", "לא", "אמרן", "אלא", "בשבתות", "וימים", "טובים", "דשכיחי", "רבים", "אבל", "בשני", "ובחמישי", "לא"]
def paragraph15 : List String := ["איני", "והא", "רב", "הונא", "קרי", "בכהני", "בשבתות", "ויו\"ט", "שאני", "רב", "הונא", "דאפילו", "רבי", "אמי", "ורבי", "אסי", "כהני", "חשיבי", "דא\"י", "מיכף", "הוו", "כייפי", "ליה"]

def words : List String := paragraph14 ++ paragraph15
abbrev priestMayDefer (inSynagogue sabbathOrFestival : Bool) := !(inSynagogue && sabbathOrFestival)
abbrev mayReadBeforePriests (sabbath priestsDeferToHim : Bool) := !sabbath || priestsDeferToHim

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 0).take 3 = ["אמר", "רב", "מתנה"]) else
  if p = «rav-huna» then decide ((words.drop 20).take 3 = ["והא", "רב", "הונא"]) else
  if p = «rabbi-ammi» then decide ((words.drop 31).take 3 = ["רבי", "אמי", "ורבי"]) else
  if p = «rabbi-assi» then decide ((words.drop 33).take 3 = ["ורבי", "אסי", "כהני"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 7).take 8 = ["לא", "אמרן", "אלא", "בשבתות", "וימים", "טובים", "דשכיחי", "רבים"]) ∧
    (priestMayDefer true f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d : Bool) :
    (inPassage «rav-matenah» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-assi» = true ∧
     (words.drop 27).take 8 = ["שאני", "רב", "הונא", "דאפילו", "רבי", "אמי", "ורבי", "אסי"]) ∧
    (mayReadBeforePriests true d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PriestDefersOnWeekdays
