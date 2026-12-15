import VerifiedTalmud.Catalog
/-! 26a:1–2. A woman pregnant or nursing from another man neither drinks nor collects her marriage contract, by Rabbi Meir; her marriage was forbidden. Rabbi Meir: he divorces her and never takes her back; the Sages: once he has divorced her he may remarry her when the nursing period ends. The flags mark the divorce and that the time has come. -/
namespace Talmud.PregnantOrNursingForAnother
open Catalog

def paragraph1 : List String := ["מעוברת", "חבירו", "ומינקת", "חבירו", "לא", "שותות", "ולא", "נוטלות", "כתובה", "דברי", "ר'", "מאיר"]
def paragraph2 : List String := ["שהיה", "רבי", "מאיר", "אומר", "לא", "ישא", "אדם", "מעוברת", "חבירו", "ומינקת", "חבירו", "ואם", "נשא", "יוציא", "ולא", "יחזיר", "עולמית", "וחכמים", "אומרים", "יוציא", "וכשיגיע", "זמנו", "לכנוס", "יכנוס"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayRemarry (p : Person) (timeCome : Bool) : Bool := if p = «rabbi-meir» then false else timeCome
abbrev sagesRemarry (divorced timeCome : Bool) : Bool := divorced && timeCome

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 13).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 5 = ["לא", "שותות", "ולא", "נוטלות", "כתובה"]) ∧
    (mayRemarry «rabbi-meir» true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 31).take 5 = ["יוציא", "וכשיגיע", "זמנו", "לכנוס", "יכנוס"]) ∧
    (mayRemarry «rabbi-meir» t = false ∧ sagesRemarry true t = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.PregnantOrNursingForAnother
