import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 109a:14. The mishna bars priests who served in the temple of Onias, and needless to say those who served idolatry; the flags mark service in Onias’s temple and in idolatry. They are like blemished priests: they share and eat but do not sacrifice; the flags mark service in Onias’s temple and a blemish. -/
namespace Talmud.PriestsOfTheTempleOfOnias
open Catalog

def words : List String := ["מתני׳", "הכהנים", "ששמשו", "בבית", "חוניו", "לא", "ישמשו", "במקדש", "שבירושלים", "ואין", "צריך", "לומר", "לדבר", "אחר", "שנאמר", "(מלכים", "ב", "כג,", "ט)", "אך", "לא", "יעלו", "כהני", "הבמות", "אל", "מזבח", "ה'", "בירושלים", "כי", "אם", "אכלו", "מצות", "(בקרב)", "אחיהם", "הרי", "אלו", "כבעלי", "מומין", "חולקין", "ואוכלין", "ולא", "מקריבין:"]

abbrev mayOffer (oniasPriest idol : Bool) : Bool := !(oniasPriest || idol)
abbrev likeBlemished (oniasPriest blemished : Bool) : Bool := oniasPriest || blemished


def participant (p : Person) : Bool :=
  if p = «חוניו» then decide ((words.drop 4).take 1 = ["חוניו"]) else
  false

theorem textualCase (i : Bool) :
    (participant «חוניו» = true) ∧
    (((words.drop 5).take 4 = ["לא", "ישמשו", "במקדש", "שבירושלים"]) ∧
    (mayOffer true i = false ∧ mayOffer false false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (b : Bool) :
    (participant «חוניו» = true) ∧
    (((words.drop 34).take 4 = ["הרי", "אלו", "כבעלי", "מומין"]) ∧
    (likeBlemished true b = true ∧ likeBlemished false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PriestsOfTheTempleOfOnias
