import VerifiedTalmud.Catalog
/-! 25a:19–20. The first flag marks clouds bound for Ammon and Moab, the second Rabbi Ḥiyya bar Lulyani’s prayer that nations who refused the Torah not get rain first. After his prayer the clouds cast the rain where they were. He is not named in the model because the only candidate entry, “Rebbi Hiyya bar Julianus”, is a Jerusalem Talmud entry. A palm gives fruit but its stump does not regrow; a cedar regrows but gives no fruit. The righteous have both qualities. -/
namespace Talmud.CloudsBoundForAmmonAndMoab
open Catalog

def paragraph19 : List String := ["רבי", "חייא", "בר", "לולייני", "שמעינהו", "להנך", "ענני", "דקאמרי", "ניתו", "וניתבי", "מיא", "בעמון", "ומואב", "אמר", "לפניו", "רבונו", "של", "עולם", "כשנתת", "תורה", "לעמך", "ישראל", "חזרת", "על", "כל", "אומות", "העולם", "ולא", "קיבלוה", "ועכשיו", "אתה", "נותן", "להם", "מטר", "שדו", "הכא", "שדיוה", "אדוכתיהו"]
def paragraph20 : List String := ["דרש", "רבי", "חייא", "בר", "לולייני", "מאי", "דכתיב", "(תהלים", "צב,", "יג)", "צדיק", "כתמר", "יפרח", "כארז", "בלבנון", "ישגה", "אם", "נאמר", "תמר", "למה", "נאמר", "ארז", "ואם", "נאמר", "ארז", "למה", "נאמר", "תמר", "אילו", "נאמר", "תמר", "ולא", "נאמר", "ארז", "הייתי", "אומר", "מה", "תמר"]

def words : List String := paragraph19 ++ paragraph20
abbrev rainGoesThere (bound prayedAgainst : Bool) := bound && !prayedAgainst
abbrev likeTheRighteous (palm cedar : Bool) := palm && cedar

def inPassage (p : Person) : Bool :=
  if p = «moab» then decide ((words.drop 11).take 2 = ["בעמון", "ומואב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «moab» = true ∧
     (words.drop 8).take 5 = ["ניתו", "וניתבי", "מיא", "בעמון", "ומואב"]) ∧
    (rainGoesThere b true = false ∧ rainGoesThere true false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (p c : Bool) :
    (inPassage «moab» = true ∧
     (words.drop 54).take 6 = ["אם", "נאמר", "תמר", "למה", "נאמר", "ארז"]) ∧
    (likeTheRighteous p c = true ↔ (p = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.CloudsBoundForAmmonAndMoab
